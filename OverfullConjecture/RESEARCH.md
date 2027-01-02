# Overfull conjecture — R01 research map (2026-12-06)

## Precise target
For a finite simple graph G of order n and maximum degree d with 3d > n, G has a proper d-edge-coloring iff every vertex subset S has at most d floor(|S|/2) induced edges. The maximum-degree parameter is that of G, not that of the induced subgraph. The induced formulation is equivalent to testing arbitrary subgraphs because including all edges on the same vertex set maximizes edge count. By Vizing, not d-colorable is class 2. The Lean model uses canonically ordered pairs, so no loops or repeated undirected edges are admitted. The empty graph is modeled without requiring a function from all potential edges into an empty palette.

## Supplied literature (initial review, not complete formalizations)
- Cao, Chen, Jing, Shan, *The overfullness of graphs with small minimum degree and large maximum degree*, 2022, DOI 10.1137/21M1432776 (10394430.pdf). For Delta-critical graphs the sufficient condition is 4 Delta - 7 delta >= 3n - 17, in integer arithmetic. The supplied arXiv:2105.05333v1 is the preprint of the same work, not an independent result. Investigate multifans and Kierstead paths.
- Qi, Ge, Feng, *An improved bound on the Overfull Conjecture for graphs with small minimum degree and large maximum degree*, arXiv:2512.07044v2 (Nov 24, 2026). Improved critical-graph inequality 3 Delta - 5 delta >= 2n - 7. Formalize criticality and the path/fan extension arguments before using the inequality to prune.
- Shan, *The overfull conjecture on graphs of odd order and large minimum degree*, arXiv:2205.08564v2. Large odd-order graphs with min degree >= (1+epsilon)n/2, complementing the even-order result. Explore matching decomposition and parity.
- Shan, *Towards the Overfull Conjecture*, arXiv:2308.16808v4. For 0 < epsilon <= 1/14, sufficiently large graphs with max degree >= (1-epsilon)n. The previous exact sufficient range Delta >= n-3 is a useful finite-order reduction.
- Plantholt and Shan, *On the Multigraph Overfull Conjecture* (10648720.pdf). Large even-order multigraph results; useful techniques in regularization/decomposition but do not substitute multigraph hypotheses for the simple-graph target.
- Dugdale, Eslahchi, Hilton, *The Hall-Condition Index of a Graph and the Overfull Conjecture*, JCMCC 35 (2000), 197–216 (vol-035-paper 14.pdf). First-page scan reviewed: establishes a Hall-condition-index variant, not ordinary edge coloring. Explore fractional/integral separation; entire scan not transcribed in this revision.
- Wikipedia, Overfull graph: background definitions and references; not the formal authority.

## Newer public literature
- Chen, Folz, Shan, *A Sharp Form of the Overfull Conjecture*, arXiv:2611.32763 (latest indexed revision reports Dec 2, 2026). Reports sufficiently large n and Delta >= 2 floor((n-1)/8). This implies the original asymptotic claim but not a universal finite-order claim. The source is a recent preprint, not assumed in Lean.
- Accompanying repository https://github.com/Altifina-Dev/overfull-lean: inspect independently and map its statement to this model; do not declare a new axiom or import unverified results. No repository code copied into R01.
- Chen, McDonald, Shan, arXiv:2607.02270, sufficiently large graphs with Delta >= (1+epsilon)n/2.
- arXiv:2607.10947 reports the Delta=4 case; check the paper and its hypotheses before formalization.

## Parallel workstreams
1. **Obstruction direction.** Formalize the matching capacity via endpoint injections and color-class packing. R01 includes a proposed proof in Soundness.lean; run and repair under Lean before treating it as certified.
2. **Critical reduction.** For a non-colorable graph choose an inclusion-minimal non-colorable edge subset at fixed palette. Prove minimality, equality of maximum degree using Vizing, then discard isolated vertices; since order decreases, the strict degree threshold persists. R01 proves candidate hereditary statements and explicitly defines the missing critical-core bridge. Seek an odd-order critical-core theorem using fan/alternating-path structure and deficiency identities.
3. **Asymptotic bridge.** Translate the new preprint/formalization into the exact local model, obtain an explicit cutoff if available, and audit all dependencies. R01 contains a conditional theorem combining a finite range and large-order range. A merely existential cutoff is insufficient for numerical exhaustive coverage.
4. **Finite range.** Enumerate labeled graphs initially, then canonical unlabeled graphs with certified coverage. Use known exact ranges and degree/criticality reductions only once formalized. Python checks each graph using independent odd-subset and exact edge-coloring tests; these are not kernel certificates. Move to verified reflection or explicit witnesses in later revisions. The cost of naive labeled enumeration is 2^(n choose 2); do not assume brute force can cover the asymptotic cutoff.
5. **Order-lifting/induction.** Try an operation that preserves the no-overfull obstruction and non-colorability while producing arbitrary large graphs with 3 Delta > n. Padding with isolated vertices alone fails because the degree remains fixed; disjoint replication also fails the degree ratio. No valid lift established yet. A valid lift would remove reliance on a numerical cutoff.

## Status
Full conjecture OPEN. No `sorry` or custom axioms in the source; Lean compilation and audit are pending because the current execution environment has no Lean/Lake and cannot reach GitHub. Python output recorded separately. No claims of a certified finite order or a new research theorem until kernel checks pass.

## R05 advance
R04 compiled and passed 13 transitive axiom audits. R05 targets the minimal bad graph reduction needed by the supplied critical-graph papers. With Vizing's bound as an explicit open premise, monotonicity and critical core existence preserve the original maximum degree and the strict n < 3 Delta hypothesis. An overfull witness in a deletion-critical graph must include all edges: otherwise its induced edge subgraph would be proper, colorable by criticality, and overfull, contradicting R04 soundness. Isolated-vertex deletion/reindexing, the Vizing proof and graph-to-paper bridges remain open. This does not establish the converse or the paper's sufficient conditions.

Orbit coverage: maps to degree-sorted vertex positions, considering all permutations within each degree block. Two graphs are isomorphic iff the minimum relabeled mask agrees; the multiplicity of that minimum is the automorphism group order. Thus the labeled orbit size is n!/|Aut|. Distinct minima and total orbit sizes equal to 2^(n choose 2) provide an independent computational coverage test. Witnesses transport across relabeling. Candidate list generated with NetworkX graph_atlas_g (3.6.1), then verified using only Python standard library plus the existing checker. Order 7 has 1,044 classes, 1,015 eligible; 2,081,356 eligible labeled graphs covered, zero counterexamples. Cumulative eligible labeled graphs 2,113,323. No Lean certification of finite coverage yet.

## R06 — hybrid candidate 2/8: exact critical deficiency and local obstruction
R05 Python gate passed on the host. R05 Lean additions remain uncompiled; R04 is the last formal baseline. R06 intentionally changes no Lean declarations or full-build gate. The following mathematical arguments are queued for Lean consolidation, not asserted as certified facts.

Let H be deletion-critical at palette k, with maximum degree at most k, and let U be its nonisolated support. H has at least one edge (the empty edge set is colorable even at k=0). Every proper edge subset is colorable, equivalent to every single-edge deletion being colorable by restriction. The following deductions do not require Vizing's theorem:

1. Connected support: if U has at least two connected components, each component's edge set is proper. Color each with k colors and combine the colorings, since edges in different components have no common endpoint. Contradiction.
2. Local degree sum: for edge uv, a k-coloring of H-uv forbids at most (d(u)-1)+(d(v)-1) colors for uv. If d(u)+d(v) <= k+1, at most k-1 colors are forbidden; a free color extends the coloring. Consequently d(u)+d(v) >= k+2. In particular every nonisolated vertex has degree >=2, since its neighbor has degree <=k.
3. Unit excess: if S is overfull, R05's candidate spanning-witness lemma implies all edges are inside S. Removing any edge e gives a k-colorable graph, so R04 soundness applied to the same S bounds the remaining edges by k floor(|S|/2). Thus |E(H)| = k floor(|S|/2)+1. All vertices of U lie in S, and the smaller U is itself overfull, so |E(H)| = k floor(|U|/2)+1 as well. The handshaking identity and degree bound imply U has odd order. Hence k >=2 and sum_{v in U}(k-d(v)) = k|U|-2|E(H)| = k-2. This is a necessary identity for critical overfull graphs, not for every critical graph.
4. Exact target reduction: for a deletion-critical graph with max degree k, an overfull witness exists iff its support is odd and its support deficiency equals k-2, provided k>=2. The reverse direction is immediate from handshaking and the overfull predicate on U. Therefore, conditional on the R05 Vizing bridge, the open conjecture reduces to showing any deletion-critical graph satisfying 3k>n has odd support and deficiency k-2. Equivalent alternative goal: exclude critical graphs with even support, and exclude odd-support critical graphs whose deficiency is at least k (deficiency has the same parity as k for odd support). This rephrasing is not a proof that such graphs cannot exist.

Lean implementation plan: add support finset (filter vertices by positive degree); prove degree-sum via counting incidence pairs, and prove edge deletion proper with erase/card_erase_of_mem. Derive unit excess using R04 coloring_no_overfull on the erased graph and R05 spanning-witness lemma. For local bound, define forbidden colors as images of the incident-edge finsets in the erased graph; union card bounded by degree sum minus two. A color outside the union exists by strict cardinality vs Fin k, then extend using a dependent if on the deleted edge. Prove connected support separately by partitioning edge sets and gluing colorings. These independent arguments are candidates for formal consolidation; do not assume them in the kernel.

Computational checks: full orbit coverage and all R05 witness checks retained; R06 checks all representatives, not only eligible graphs. For each, search at Delta and validate a Delta+1 coloring. For class-2 candidates, independently validate every found single-edge deletion coloring, classify criticality, inspect every overfull subset for unit excess and spanning property, verify connectivity and local degree-sum on all critical edges, and check the exact support deficiency. Negative coloring decisions use the existing complete backtracker (not a kernel certificate); all critical graphs found have an explicit numerical overfull obstruction. Recorded totals must match a fresh read-only execution. No extension beyond order seven or formal bound promotion is claimed.

## R07 — hybrid candidate 3/8: alternating chains and elementary length-two fans
R06 passed on the host. R07 preserves all Lean source and the entire full-build entry point byte-for-byte. The following deductions are prepared for Lean consolidation; no new certified theorem is claimed. Let H be deletion-critical at palette k, with max degree <= k, let xy be an edge, and let phi be any proper k-edge coloring of H-xy. For each vertex v, M(v) is the set of colors not incident at v in this coloring. All subsequent arguments use support U (nonisolated vertices of H), not the ambient set of vertices.

1. **Kempe linkage.** M(x), M(y) are nonempty because the removed edge decreases their degrees by one. They are disjoint, else a common color extends phi to H. For every a in M(x), b in M(y), the a/b component containing x must contain y. Indeed, if not, exchange a and b throughout that component. Properness is preserved because no a/b edge exits the component, and b becomes missing at x while remaining missing at y. This extends the coloring across xy, contradiction. The two-color component is a path with endpoints x,y: each vertex has at most one incident edge of each color, and x and y each have degree one in that component since M(x) and M(y) are disjoint. Swapping along the path exchanges their missing colors.
2. **Elementary length-two fan.** Suppose z is a neighbor of x distinct from y and phi(xz)=b in M(y). Rotate: color xy with b, remove the color of xz. The new deletion coloring has M'(x)=M(x), M'(z)=M(z) union {b}, M'(y)=M(y) minus {b}. The endpoint-disjointness lemma shows M(x) intersect M(z) is empty. Suppose c belongs to M(y) intersect M(z), and choose a in M(x). Necessarily c != b since b was present at z, and a differs from both b,c since both are present at x. The a/c subgraph is unchanged by the rotation. In the original deletion coloring, linkage forces the a/c component at x to be a path ending at y. In the rotated coloring, linkage forces that very same component to be a path ending at z. As y != z, contradiction. Thus M(x), M(y), M(z) are pairwise disjoint. Counting their cardinalities gives d(x)+d(y)+d(z) >= 2k+2.
3. **Many distinct neighbors and the degree-two consequence.** Each missing color at y appears at x exactly once (endpoint-disjointness and properness), and the corresponding colored edge at x has a distinct other endpoint z because H is simple. There are exactly k-d(y)+1 such neighbors z. Each has d(z) >= 2k+2-d(x)-d(y). In particular d(y)=2 implies d(x)=k by the R06 endpoint-degree bound; then all k-1 remaining neighbors of x have degree k. This is a restricted adjacency lemma, not a proof of the full Vizing adjacency lemma.
4. **Exact global elementarity criterion.** For a color a, let t(a) count vertices in U at which a is missing. If its matching has m(a) edges then t(a)=|U|-2m(a); hence t(a) has the parity of |U|. Summing gives sum_a t(a)=sum_{v in U}(k-d(v))+2. In a deletion-critical graph with max degree <= k, there is an overfull witness iff the missing-color sets on U of a deletion coloring are pairwise disjoint (equivalently all t(a)<=1). Forward: R06 unit excess and odd support imply |E(H-xy)|=k floor(|U|/2); every color class reaches its matching capacity, so each misses exactly one support vertex. Reverse: pairwise disjointness implies each t(a)<=1; even support would force every t(a)=0 by parity, contrary to the nonempty endpoint missing sets. Odd support therefore forces each t(a)=1. Summing matching sizes yields |E(H)|=k floor(|U|/2)+1, making U overfull. Consequently one elementary deletion coloring suffices, and if one exists every deletion coloring is elementary. This equivalence does not assert that local elementary fans imply global elementarity.
5. **Boundary stress case.** Petersen minus one vertex has order 9, max degree 3, 12 edges, and total deficiency 3. Exact independent edge-color search and all vertex subsets establish no 3-coloring and no overfull subset; all 12 edge deletions have verified 3-colorings. Its non-elementary deletion colorings nevertheless satisfy all local chain and length-two fan conditions. It is outside the conjecture because n=3 Delta, not n<3 Delta. The intended next step is to exploit the strict threshold and propagate elementary sets, or use other structural approaches; the local properties alone cannot imply the global criterion without additional hypotheses. This boundary example is a single tested graph, not exhaustive order-nine coverage.

Lean plan: formalize missing colors as complement of the incident color image in Fin k, deletion coloring as a map on the erased edge subtype, proper component swaps via a two-color reachable relation, and rotation with explicit edge-equality cases. Prove missing-set card via finite injectivity, component closure, and the path endpoint uniqueness lemma; apply to length-two fans and to global elementary equivalence independently. These complement R05 and R06 rather than replacing their pending proofs. No custom axioms or sorry introduced.

Read-only computational checker: R07 reruns prior R05 orbit coverage and R06 structural checks. Then reclassifies the atlas graphs and independently verifies one deletion coloring per critical edge; tests every available endpoint missing-color pair and every length-two fan in that coloring, actually performs and checks Kempe swaps and fan rotations, checks degree-two saturation and matching parity/deficiency. The checker does not enumerate all possible deletion colorings; universal statements rely on the arguments above and future Lean certification. All 36 critical representatives, 376 deletion colorings, 571 alternating pairs/swaps, 934 fans/rotations, 94 degree-two orientations and 376 elementary-support equivalence checks passed. The Petersen boundary separately passed 12 deletion colorings, 18 pairs/swaps, 30 fans/rotations and 6 degree-two orientations, all 12 non-elementary. R07 does not increase exhaustive order coverage.

## R08 — hybrid candidate 4/8: regular double, odd cuts and safe matching reduction
R07 passed on the remote worker; R04 remains the last full formal gate. Preserve all R05–R07 Lean and Python checks. Work below is a candidate for formal consolidation, not a new certified theorem.

Let G be a simple graph with degrees at most k (normally k=Delta), and define d_k(v)=k-deg(v). For S subset V write D(S)=sum_{v in S} d_k(v), c(S)=|partial_G S| and e(S)=|E(G[S])|. Counting incident edges gives D(S)+c(S)=k|S|-2e(S). Even S cannot be overfull. For odd S, overfullness is exactly D(S)+c(S)<k. This formulation uses the ambient vertex set, including isolated vertices.

Construct a loopless multigraph H=D_k(G) with vertices V×{0,1}, horizontal copies of every edge in each layer, and d_k(v) distinct parallel vertical edges between copies of v. H is k-regular. A proper k-edge coloring of G extends by using the same colors in both layers and assigning the missing colors at v bijectively to the vertical edges. Each color then gives a perfect matching of H. Conversely a partition of E(H) into k perfect matchings restricts to a proper k-edge coloring of G. This also works for k=0 with an empty partition.

For a vertex subset of H with layer subsets A and B, its cut size is c(A)+c(B)+D(A symmetric-difference B). Each horizontal edge crossing A symmetric-difference B crosses exactly one of A,B, so c(A)+c(B)>=c(A symmetric-difference B). If |A|+|B| is odd then |A symmetric-difference B| is odd. Thus if G has no overfull set then every odd cut of H has size >=k. Conversely use B=empty to turn any original overfull set A into an odd cut of H smaller than k. In fact for nonempty V the two minimum values are equal: min odd cut of H = min odd S (D(S)+c(S)). Empty V has no odd subsets and both universal conditions hold vacuously.

For k>0, Edmonds' perfect matching polytope theorem gives a fractional perfect matching decomposition of H from the constant edge vector 1/k when all odd cuts have size at least k. The theorem applies to distinct parallel edges as well (or reduce the polytope to the underlying simple graph and split each parallel-edge coordinate). Restriction to G gives a fractional edge coloring of total weight k. This external theorem is a named input, not an axiom added to Lean. Reference: https://www.extremalcombinatorics.com/optimization/notes/sec_matchingGeneral.html and https://www.sciencedirect.com/science/article/pii/S0095895604000772. Fractional integrality of the matching polytope does NOT imply that the vector k*(1/k) can be decomposed into exactly k integral perfect matchings; the latter is the missing integer-decomposition property.

Safe matching subproblem: if H is k-regular and has every odd cut >=k, a perfect matching M can be removed while preserving the corresponding (k-1)-regular odd-cut property iff |M intersect partial_H S| <= |partial_H S|-k+1 for every odd S. In particular M crosses every tight odd cut (of size k) exactly once; tight-cut control alone need not suffice for larger cuts. An integral factorization provides such a matching (when k>0). For the original G, a matching N that covers every degree-k vertex gives residual degrees <=k-1. The residual has no overfull set at palette k-1 iff |N intersect E(G[S])| >= e(S)-(k-1)floor(|S|/2) for every odd S. This follows by subtracting the removed internal edges, and even sets are handled by residual degrees. A safe matching in the double restricts to such an N (residual original odd-set inequalities follow from residual double odd-cut inequalities applied to left-only subsets; the residual double need not itself be a regular double). If n<3(k-1), k>=2, and the conjecture is established at smaller maximum degrees, such an N suffices: residual maximum k-1 uses the conjecture, residual maximum <=k-2 uses Vizing upper bound; then add N as a new color. This is conditional on Vizing and the smaller-degree conjecture, and does not cover the entire threshold strip. The difficult step is proving a safe matching exists under the appropriate hypotheses; no assertion of that existence here.

Boundary: Petersen minus one vertex (n=9,k=3) has no overfull set and has a 3-regular double with min odd cut 3, yet no integral 3-factorization. The exact checker enumerates all perfect matchings of the full Petersen graph (six, each original edge occurs twice); restricting them to G with weight 1/2 produces an explicit fractional coloring of weight 3. The checker independently enumerates all 16 perfect matchings of the 18-vertex double; deleting each leaves a 2-regular graph with a closed odd component, violating the odd-cut requirement. Thus not even a first safe matching exists there. The graph is outside the strict threshold and is not a counterexample to the conjecture.

Lean consolidation plan: formalize subset degree/cut arithmetic on the existing canonical graph model before introducing the indexed multigraph (distinct edge IDs for parallel edges). Prove the symmetric-difference crossing inequality pointwise, sum it, and prove the exact odd-cut equivalence. Separate the color lift and restriction constructions from the fractional matching theorem. Formalize the residual matching identity and conditional smaller-degree induction bridge; keep the safe matching existence goal open. These are independent of the previous Kempe workstream.

Exact checks: for all 1,253 coverage-checked atlas representatives through order 7, check 144,923 subset identities, construct the regular double, exhibit 69 original overfull odd-cut witnesses or 1,184 integral factorizations (5,140 matching classes). For all 36 critical doubles enumerate all 446,784 pairs of layer subsets and directly count multiedge cuts; check the minimum odd cut identity. Boundary checks separately enumerate 262,144 layer subset pairs and all 16 perfect matchings; verify fractional certificate and odd residual component for each. Zero eligible counterexamples; no new exhaustive order or Lean coverage claim. No external runtime dependencies. Fresh read-only checks compare against results/R08.json, with earlier stages retained.

## R09 — hybrid candidate 5/8: parity, degree profile and subcubic threshold
R08 host Python gate passed. R04 is still the last full formal gate. All preceding checks and Lean source remain unchanged.

### Even support and subcubic critical reduction
Let H be deletion-critical at k=Delta, U its nonisolated support, D=sum_{v in U}(k-d(v)). As in R07, in a proper k-coloring of H-xy each color misses a number of vertices of U of parity |U|; the total missing-color multiplicity is D+2. The endpoint missing sets are disjoint and have total size 2k-d(x)-d(y)+2. If |U| is even, every one of these colors must miss at least two support vertices. Consequently D+2 >= 2(2k-d(x)-d(y)+2), i.e. D >= 2(2k-d(x)-d(y)+1), for every edge xy. In particular an even-support regular graph cannot be deletion-critical. More generally every elementary vertex set in a deletion coloring contributes twice its missing-color cardinality to the lower bound on D+2 in even support. If |U| is odd and H is not overfull, the degree sum and |E(H)|<=k(|U|-1)/2 imply D>=k.

For k=3, minimum support degree >=2 (R06), so D equals the number of degree-two vertices. By R07 degree-two saturation, every such vertex has two degree-three neighbors, and a degree-three vertex has at most one degree-two neighbor. Counting these incidences gives |U|>=3D. If |U| is odd and H has no overfull witness, then D>=3, so |U|>=9. If |U| is even, D>=2 from any edge, hence some degree-two vertex exists; applying the stronger even-support bound to its incident edge yields D>=4, whence |U|>=12. Thus any nonoverfull subcubic critical graph with k=3 has at least 9 support vertices. For k=2, connected support and minimum degree two force a cycle, and an even cycle is 2-colorable by alternation. An odd cycle is overfull. For k<=1 every simple graph is k-colorable. These yield the full strict-threshold case k<=3 once the critical-core maximum-degree preservation (conditional on Vizing upper bound), connectivity, elementary fan saturation, cycle argument, and parity/counting lemmas are formalized. This is a deductive candidate, not a kernel-certified result. The k=3 proof needs only the R07 restricted adjacency result, not the full Vizing adjacency lemma.

### Degree distribution inequalities (independent route)
For arbitrary k, use Vizing's adjacency lemma (VAL) as an explicitly external premise: for any oriented edge xy of a Delta-critical graph, x has at least k-d(y)+1 neighbors of degree k other than y. Reference https://dwest.web.illinois.edu/pubs/discharg.pdf (Theorem 4.3), and the supplied papers using VAL. Each nonisolated vertex has at least two major (degree-k) neighbors: apply VAL to any neighbor; if it is major, the excluded neighbor supplies the second, otherwise the bound is already >=2. Let L_q={v in U:d(v)<=q}, with 2<=q<k. If x has a neighbor y in L_q, VAL implies at least k-q+1 major neighbors, all outside L_q. Hence |N(x) intersect L_q|<=max(0,d(x)+q-k-1), also true if no such neighbor. Double count directed incidences to deduce sum_{y in L_q}d(y)<=sum_{x in U}max(0,d(x)+q-k-1). This is a necessary linear inequality on the degree histogram for each q; it is not sufficient for criticality.

Let A be the major vertices and B=U\\A. Each x in A distributes charge 1/(d(y)-1) to each neighboring y in B. If x has b deficient neighbors, VAL gives b<=d(y)-1 for every such y; hence the outgoing charge is at most 1. Every y in B has at least two major neighbors, so receives at least 2/(d(y)-1). Summing gives |A|>=sum_{y in B}2/(d(y)-1). All rational arithmetic is exact. This can constrain potential counterexample profiles independently of the matching approach. VAL itself remains a named premise until formalized, not a new axiom. The inequalities and parity bounds alone are not claimed to settle the unrestricted conjecture.

### Exact tests and order-eight restricted coverage
All 36 atlas critical representatives satisfy VAL (752 oriented edges), 381 local threshold bounds, 57 global histogram inequalities, 164 charge budgets and 36 global rational charge inequalities. There are 376 parity checks; none of the atlas critical graphs has even nonisolated support, so the even-support bound is a deduction, not directly exercised on such a critical example in this data. The Petersen-minus-vertex graph separately exercises 12 odd-nonoverfull bounds and 24 VAL orientations at equality n=3k. Its support size is 9, deficiency 3, and number of major vertices 6, saturating the subcubic incidence bound.

The order-7 atlas coverage checked by R05 gives 150 subcubic parents. Every order-eight graph with maximum degree <=3 is generated by taking a subcubic order-seven parent and adding one vertex adjacent to a subset of at most three unsaturated vertices. Enumerate all 4,443 extensions, canonicalize with exact degree-block permutations, deduplicate to 424 representatives and count exact orbit weights. Independent degree-capacity recursion counts labeled graphs: remove the last vertex, enumerate each eligible neighbor subset, decrement corresponding capacities, and recurse, summing all branches. Sort residual capacity tuples only for memoization (relabeling symmetry); distinct subsets still contribute separately. Counts at cap 3 and cap 2 independently verify total subcubic coverage and exact maximum-degree-three coverage. Of 378 eligible representatives, 360 have validated 3-colorings and 18 have verified overfull witnesses. These cover 5,499,165 additional eligible labeled graphs at order eight; 5,354,685 colorable and 144,480 overfull. No counterexamples. No claim about graphs of order eight with maximum degree >=4. Combined with R05, 7,612,488 eligible labeled graphs are computationally covered; general all-degree exhaustive order remains seven. The entire test is read-only, no dependencies beyond Python standard library. All prior stages continue to execute.

Lean consolidation: reuse the R07 missing-color count and parity lemma, prove the even-support inequality by summing cardinalities of disjoint endpoint colors, and the subcubic incidence estimate by summing neighbor counts. Separately prove the histogram and rational charging lemmas with VAL an explicit premise. Use a finite connected 2-regular cycle lemma for k=2. The exact extension and recurrence checks are computational evidence until formal completeness and witness translation are proved.

## R10 — hybrid candidate 6/8: unrestricted order eight and explicit dense constructions
R09 passed its host Python gate. Preserve all earlier evidence and Lean source. The new order-eight candidate list was produced by extending every coverage-checked order-seven representative with all 128 possible neighborhoods of a new vertex, then canonicalizing and deduplicating. Completeness at verification time does not depend on trusting this generator: repeatedly refine the degree partition by the signature (old color, sorted multiset of neighbor colors), assign new colors in lexicographic signature order, and stop when the number of blocks stabilizes. Each refinement is isomorphism invariant and never merges blocks. Enumerate every bijection into consecutive canonical positions within each final block; the minimum edge mask is an exact canonical form. Two isomorphic graphs have identical sets of such masks; conversely equal masks exhibit an isomorphism. The number of bijections attaining the minimum equals the automorphism group order, because any two such bijections differ by an automorphism and every automorphism preserves the invariant blocks. Thus summing n!/|Aut| over pairwise distinct classes counts disjoint labeled orbits. The sum equals 2^28, proving coverage in the Python model. Independently cross-check the orbit mass at each maximum degree using R09's exact residual-capacity recursion. The checker recomputes the canonical forms, not merely the number of rows in the ledger. For each class, either verify a proper k-coloring or verify a specific overfull set directly; those witnesses suffice, without accepting a failed search as a noncolorability certificate. If an overfull graph has a deletion that still contains an overfull set at palette k, it is not deletion-critical; otherwise require verified k-colorings of every deletion. Recheck R09 parity and VAL constraints on all critical representatives. The order-eight critical classes all have odd nonisolated support (and hence are isolated-vertex extensions of smaller critical graphs); the even-support route is still untested on a critical example. This extension proves no general-order statement by itself.

### Independent constructive dense-subclass route
For even n=2m, label the vertices by infinity and the residues modulo q=2m-1. Color a finite edge {x,y} by (x+y)/2 mod q, and edge {infinity,x} by x. Division by 2 means multiplication by its inverse (q+1)/2 modulo odd q. For a finite vertex x, all finite-neighbor colors are distinct by cancellation, and none equals x (that would force y=x); the infinity edge supplies precisely color x. At infinity the colors are distinct. Each color therefore forms a perfect matching. Consequently every graph of even order and maximum degree n-1 satisfies the conjecture, by restriction of the complete-graph coloring. For odd n, use all residues modulo n and the same finite-edge formula: each color is a matching of (n-1)/2 edges missing exactly its own residue. For either parity, if the complement contains a matching of floor(n/2) edges, choose a vertex permutation sending that matching onto color zero of the cyclic complete-graph coloring. Its edges are absent in G, so restricting the other color classes gives a proper coloring using n-1 colors for odd n, or n-2 colors for even n. This settles the stated sufficient-condition subclasses when those numbers equal the maximum degree. For odd n with k=n-1, a proper subset cannot be overfull: for even size s the degree bound suffices, and for odd s<=k, the complete-graph capacity s(s-1)/2<=k floor(s/2) suffices. Thus only the full vertex set can be overfull, equivalently the complement contains fewer than (n-1)/2 edges. Having at least that many complement edges does NOT ensure that they contain a near-perfect matching; the construction does not handle all such graphs. In even order k=n-2 the perfect matching in the complement is likewise a sufficient, not necessary condition. These are explicit classical factorization constructions, not a novel resolution of the dense cases. Lean consolidation: define the modular coloring on Fin q, prove invertibility/cancellation for odd q, show properness and restriction through a permutation, and integrate into the general degree/order split. The exact checker tests complete cyclic colorings and class-removal relabelings for all orders 2..40, and exercises the sufficient conditions over all verified atlas and order-eight classes. No Lean theorem is promoted before the full gate.

## R11 — hybrid candidate 7/8: exact matching removal and tight-set uncrossing
R10 host gate passed. Continue the R08 matching approach without assuming that a safe matching exists. For a non-overfull simple graph G with maximum degree k>=1, put e(S)=|E(G[S])| and f(S)=k|S|-2e(S)=cut(S)+sum_{v in S}(k-d(v)). For each odd S, f(S)>=k. Its integral slack is t(S)=(f(S)-k)/2. A matching M is safe at palette k-1 iff it covers all degree-k vertices and for every odd S, |M intersect E(G[S])| >= (|S|-1)/2 - t(S). This follows by subtracting the number of removed internal edges from e(S); even sets are automatically non-overfull under the new degree bound. Sets of odd size strictly less than k cannot obstruct (complete-graph capacity is s(s-1)/2 <= (k-1)(s-1)/2), nor can sets with nonpositive required removal. Do NOT discard size k when k is odd. In a tight odd set (t=0), a safe matching must match all but one vertex internally. Every color class in a proper k-coloring is safe. Conversely a safe matching only establishes the residual degree and density hypotheses, not its colorability; an induction needs a separate proof of the residual threshold, or an appropriate alternative class theorem. In particular n<3k does not imply n<3(k-1), and the residual maximum degree may be smaller than k-1. A fixed-palette induction must account for that separately.

### Tight odd-set uncrossing (general order)
For disjoint sets X,Y write e(X,Y) for crossing edges between them, and def(X)=sum_{v in X}(k-d(v)). Let A,B be tight odd sets (f(A)=f(B)=k), I=A intersect B, P=A\\B, Q=B\\A, U=A union B, R=V\\U. Expanding internal edge counts gives f(A)+f(B)=f(I)+f(U)+2e(P,Q). If |I| is odd, |U| is odd, so f(I),f(U)>=k; equality forces I,U tight and e(P,Q)=0. If |I| is even, P,Q are odd, and expanding cuts and deficiencies instead gives f(A)+f(B)=f(P)+f(Q)+2(def(I)+e(I,R)). Consequently P,Q are tight, every vertex in I has degree k, and I has no edges to R. All terms are nonnegative, and singleton sets are tight automatically. For distinct inclusion-minimal nontrivial tight odd sets, the odd-intersection case permits only a singleton intersection (otherwise it is a proper nontrivial tight subset). In the even nonempty intersection case each difference is a proper tight odd subset and must be singleton. The remaining case is disjointness. Every nontrivial tight odd set has size at least k, by e(S)=k(s-1)/2 <= s(s-1)/2 and s>1. Thus three pairwise disjoint nontrivial tight sets are impossible when n<3k. These are exact deductive identities; they do not prove safe matching existence. Lean plan: finite-set partition identities and edge-count additivity, followed by Nat/Int arithmetic and minimality; keep graph-level bridge distinct from scalar identity proofs.

### Counterexample to tight-only matching strategy
Take a 5-cycle on 0,1,2,3,4 (edges 01,12,23,34,40) with leaf 5 attached to 1. Maximum degree k=3; the graph is 3-colorable (alternate two colors on four successive cycle edges, use third on the fifth; give leaf edge the color absent at 1). It has no overfull set relative to 3 and no nontrivial tight odd set: size 3 has at most 2 edges since graph is triangle-free, size 5 has at most 5 edges, less than 6. The matching consisting solely of edge 15 covers the unique degree-3 vertex and satisfies all tight odd sets (singletons vacuously), yet leaves a 5-cycle requiring three colors, overfull at residual palette 2. Here the cycle subset has slack 1 and requires removal of at least one internal edge. Hence tight-only saturation is insufficient even strictly inside the conjecture range n<3k. Any induction must address positive slack as well. The verifier discovers this example deterministically from the atlas and checks residual color-capacity directly for every enumerated matching. It additionally checks the Petersen-minus-vertex boundary: among 134 matchings, 8 cover all degree-3 vertices, none is safe, and 6 of those pass tight-only saturation. This is a boundary obstruction, not a counterexample to the conjecture.

### Exact computational evidence
All R05–R10 stages preserved. Across 13,599 graph representatives through order eight (including orders 0 and 1), R11 checks 13,390 non-overfull positive-degree graphs, 2,600 nontrivial tight sets, 1,897 inclusion-minimal tight sets, and 7,036 pairs of distinct tight sets; the minimal pair split is 356 disjoint, 362 singleton intersections, 1,361 single-vertex exchanges. The strict-threshold packing condition is checked on 13,324 positive-degree non-overfull graphs. Validated proper colorings give 69,199 safe color classes. For non-overfull positive-degree graphs through order seven, enumerate all 54,079 matchings by branching on the first unmatched vertex (leave it unmatched, or pair it with each available neighbor). For each, compare the exact inequality criterion to independent residual-degree and overfull checks. Of 29,492 degree-saturating matchings, 28,596 are safe and 896 unsafe, including 193 that meet every tight-set constraint. Order eight only checks color-class witnesses and odd-set structure, not every matching. No new exhaustive graph order or Lean-certified theorem is claimed. All Lean sources and verify_build.py remain byte-identical to R10; consolidation follows the hybrid boundary.

## R12 — batch boundary: component-aware induction and cumulative formal source
R11 completed hybrid candidate 7/8 on the remote worker. R12 adds the actual graph-level deletion and matching extension bridge, unit excess, internal-edge partition identity, exact no-overfull criterion after deletion, partition coloring glue, free-color extension and common-missing-color obstruction, internal-edge supermodularity, odd-intersection tightness, and an abstract symmetric endpoint-coloring interface. Arithmetic theorems record the exact deficiency identity, endpoint parity bound, subcubic support bounds, odd-cut deletion inequality and uncrossing/packing constraints. All are candidates pending compilation and named axiom audits; arithmetic lemmas do not replace graph-level incidence, fan or degree-sum proofs. VizingUpper and the lower-degree converse appear as explicit hypotheses in the induction theorem, not axioms. R08 regular-double construction and fractional matching decomposition, R07 alternating path/fan theorem, R09 adjacency lemma and full parity/discharging bridge, R10 actual modular cyclic construction, R11 even-intersection graph partition identity, and the complete orbit-to-Lean certificate bridge remain open formalization obligations. No proof of the full conjecture is asserted.

### Component-aware matching induction
For a non-overfull graph G with palette k, let M be a matching such that H=G-M has maximum degree at most l=k-1 and no overfull set at l. Suppose every connected component C of H either has maximum degree <l (Vizing yields an l-coloring), has maximum degree <=1 (elementary coloring), or has maximum degree l and order strictly less than 3l (the lower-degree converse applies to C, since any overfull subset of C would also be overfull in H at l). Color components independently with the same l colors; touching edges lie in the same component. Give all M edges the new color l. This proves a conditional induction step without requiring n<3l for the entire residual graph. For a minimal counterexample by maximum degree k, the lower-degree converse holds at all orders satisfying its threshold, so no matching can meet this sufficient condition. The `safe_matching_induction` theorem currently covers the whole-residual graph case and `partition_color_glue` establishes the coloring combination interface. Component reindexing and the unconditional Vizing theorem are not yet formalized. The exact Python checker tests the sufficient condition including degree <=1 base cases, explicitly reconstructs local colorings and checks the assembled original coloring; it does not assume the conjecture for those components.

Across 13,324 eligible non-overfull representatives, there are 117,769 matching candidates, 90,386 whole-graph induction steps, 91,686 component steps (1,300 extra), 13,238 representatives with a tested component step, and 86 without. Through order seven the matching search is exhaustive, and 22 representatives lack such a matching. A smallest obstruction has n=6, k=3, edges 01,04,12,15,23,34,35,45. It is colorable, so the sufficient condition is not necessary. At order eight, the 64 unresolved representatives only fail the tested color classes; no assertion about other matchings is made. This route cannot prove the whole conjecture by itself without an additional argument for the obstructions. All earlier Python checks pass; overall exhaustive computational order stays eight (270,396,560 eligible labeled graphs).

## R15 — constructive extension coverage and minimal overfull pair inequality
R14 passed the full gate, including all 42 named axiom audits. New hybrid batch candidate 1/8. We now provide a second, constructive coverage argument rather than trusting orbit-size arithmetic or an isomorphism solver. Let R_n be the supplied representative masks at order n. R_0 contains the unique empty graph. For each R in R_n and every subset A of its n vertices, add vertex n with neighborhood A. Store an explicit permutation p on n+1 vertices and a target index in R_(n+1), and verify that the canonical unordered edges transported by p are exactly the target edges. Inductively any graph on n+1 vertices can be restricted by deleting vertex n; by the induction hypothesis its restriction is isomorphic to some R in R_n. Extend that permutation to fix vertex n, and take A to be the image of its neighborhood. Composition with the stored extension permutation exhibits an isomorphism to the target representative. This induction does not require uniqueness of representatives, automorphism counts, or correctness of the generator's canonicalization algorithm. The checker requires every parent/subset row, including empty and full subsets, and verifies bijectivity and full equality of edge sets, not merely inclusion. It independently recomputes maximum degree and eligibility of each representative, and checks an explicit proper coloring or an explicit overfull subset. Transport the coloring by the inverse edge bijection, or transport the subset by the inverse vertex permutation; the edge-count and degree identities follow from the bijections. This gives a constructive finite proof architecture, but not a Lean theorem yet. At consolidation, formalize deletion/extension decomposition, permutation extension and composition, invariance of delta, Colorable and HasOverfull, and a reflected certificate checker with a kernel-proven soundness theorem. Do not use native_decide or unverified external results as accepted axioms. Certificate generation is optional and separate from the read-only verification entry point.

General-order deduction: let S be an inclusion-minimal overfull subset for palette k >= delta(G). For distinct u,v in S, write s=|S| and excess q=e(S)-k floor(s/2)>0. Minimality implies e(S minus {u,v}) <= k floor((s-2)/2), so d_S(u)+d_S(v)-1_{uv in E} >= k+q. This is exact for arbitrary finite simple graphs, independently of the conjecture's threshold. Also s is odd (degree sum excludes even overfull sets) and s>k (complete-graph capacity excludes smaller odd sets). Thus every minimal overfull set has internal degree at least q+1 when s>=2, since the other endpoint has degree at most k and in fact one can sharpen using adjacency. More precisely, for any vertex u in S with an internal neighbor v, the pair inequality gives d_S(u)>=q+1; if u had no internal neighbor the pair inequality would contradict d_S(v)<=k. This constrains candidate overfull witnesses and supplies a second graph-level target for Lean. The checker certifies minimality by checking every proper subset of each recorded witness, then checks the pair bound directly by counting removed edges. No conjecture proof or formal finite-order promotion is claimed.

## R16 — cut-port gluing and smaller-order reductions (second batch 2/8)
R15 passed the remote Python gate. Preserve R14's 42 audited theorems, all R05–R15 checks, all shared dependencies and verify_build.py. New arguments below are deductive candidates, not Lean-certified.

### Critical support is 2-connected
For an edge-deletion-critical graph at palette k, the nonisolated support is connected, has at least three vertices, and has no cut vertex. Indeed, if v separates two nonempty edge parts, each proper part has a k-coloring by criticality. At v, the two incident color sets have sizes equal to the degrees in the parts. Their sizes sum to d(v)<=k. Permute one part's palette so the two color sets are disjoint, and combine the colorings. Contradiction. Connected support with at least three vertices and no cut vertex has no bridge. This uses only finite palette permutations and criticality, not Vizing's adjacency lemma.

### Exact two-port compatibility
Partition the support into nonempty sides A,B with exactly two crossing edges, ordered consistently on the two sides. Attach a separate leaf (port) for each crossing edge on either side. A side admits pattern E if some proper k-coloring of its internal edges and ports assigns equal colors to the two ports; pattern D if distinct. Two sides glue to a proper coloring of the original graph iff they share a pattern: any global coloring restricts to both sides, and any common pattern allows a palette permutation on B mapping its ordered port colors to those of A. Extend the partial bijection arbitrarily on remaining colors. If terminals are distinct, E is equivalent to k-colorability of the side with one extra edge joining its terminals (allow a parallel edge in this equivalence); if terminals coincide E is impossible. D is equivalent to adding a common fresh vertex adjacent to the two terminals, with two edges (parallel if terminals coincide). These equivalences are exact by transferring the port colors. In a critical graph with both sides of size at least two, both induced sides are connected: otherwise each component on a side must have at least two crossing edges because there are no bridges, impossible with a total of two. Thus each side has an internal edge. Both terminal pairs are distinct by the no-cut-vertex result. Delete an internal edge on the opposite side; a k-coloring of the resulting graph witnesses at least one feasible pattern on the intact side. Since patterns cannot overlap, exactly one side forces E and the other forces D. Singleton sides are excluded from the smaller-order deduction.

### Reduction of a hypothetical smallest counterexample
Let G have k=delta(G)>=2, n<3k, no overfull set at k, and be a minimum-order counterexample among all degrees (or among counterexamples of degree k), assuming VizingUpper. Such a graph can be taken edge-deletion-critical on its connected support by R05 critical-core reduction, and minimum order excludes isolated vertices. Suppose G has a two-edge cut with both sides of size >=2. Orient A to force E, B to force D. Form P from A by joining its two distinct terminals to a fresh vertex. P has max degree <=k, order |A|+1<n, and is not k-colorable by E-only. Form Q from B by adding an edge between its distinct terminals, provided they are nonadjacent in B. Then Q is simple, max degree <=k, order |B|<n, and is not k-colorable by D-only. VizingUpper forces delta(P)=delta(Q)=k, since delta<k would imply k-colorability. By minimal order and the strict threshold, P and Q must both have overfull subsets at k.

P can be overfull iff A has even size and every vertex of A has degree k in G. Proof: an overfull subset must contain the fresh vertex x, be odd (degree sum), and have form T union {x} for even T subset A. Let t in {0,1,2} count its x-incident edges. The sum of original degrees on T is at least 2e(T)+t and at most k|T|. Overfullness e(T)+t>k|T|/2 therefore forces t=2, 2e(T)=k|T|-2, and equality in the degree bound. Hence all T vertices have original degree k, and there are no original edges from T to A minus T. Both cut terminals lie in T and A is connected, so T=A. Conversely even saturated A gives e(A)=k|A|/2-1, and the full P has one unit excess. Q is overfull iff B has a tight odd subset S containing both terminals: only the new edge can create excess, so its endpoints must lie in S and e_B(S)=k floor(|S|/2). If both conditions hold, A union S is odd and has exactly k(|A|+|S|-1)/2+1 internal edges (two crossing edges), contradicting no overfull in G. Consequently in a smallest counterexample every nontrivial two-edge cut has adjacent terminals on its D-only side; in particular no such cut has both terminal pairs nonadjacent. This does NOT exclude singleton cuts, nor the adjacent-terminal case (parallel edge would fall outside the simple-graph conjecture). It is a reduction conditional on VizingUpper and minimal order, not a proof of the conjecture.

### Checks
The read-only checker reclassifies all 62 critical representatives through order eight by explicit deletion colorings and checks vertex-deletion connectivity and every support bipartition. Positive controls are all connected-support k>=2 non-overfull representatives through order six. For two-edge cuts it tests both possible patterns on each side by exact backtracking and validates any explicit glued coloring. For nonoverfull sides with distinct terminals it checks the path-density equivalence and, when the terminals are nonadjacent, the extra-edge density equivalence. The Petersen-minus-vertex boundary has only singleton two-edge cuts; an additional 13-vertex 3-critical nonoverfull graph is constructed by replacing its first edge with K4 minus one edge, joining the two degree-two gadget vertices to the original endpoints. Its nontrivial two-edge cuts exercise both smaller-order reductions; one path reduction is overfull and the corresponding extra-edge reduction is nonoverfull, and another has the reverse situation. It lies outside the strict threshold. Neither boundary graph is a counterexample. R16 does not expand graph coverage or promote any Lean theorems. At consolidation, implement finite palette permutations, port restriction/glue, induced side reindexing and degree/edge-count identities, and the conditional smaller-order theorem. Exact Python tests do not establish universal cut lemmas.

## R17 — two-vertex separators, overlap spectra and incidence parity (second batch 3/8)
R16 passed the remote Python gate. Preserve all 42 R14 audited declarations and the unchanged full verification entry point. The following general-order deductions await Lean formalization; no graph order is newly certified.

Let the nonisolated support split into I, J and two distinct terminals x,y, with I,J nonempty and no edges from I to J. Partition the edges into A supported on I union {x,y} and B supported on J union {x,y}; assign xy to exactly one side if present. Both proper edge parts of a critical graph are k-colorable. In a pair of proper colorings let A_x,A_y,B_x,B_y be the incident color sets, let a_x,a_y,b_x,b_y be their sizes, and let t=|A_x intersect A_y| and u=|B_x intersect B_y|. The sizes are the corresponding degrees in the parts. A simultaneous palette permutation of B avoids color conflicts at both terminals if and only if

    a_x+b_x <= k, a_y+b_y <= k,
    a_x+a_y-k <= t-u <= k-b_x-b_y.

Proof: use the bipartite compatibility graph on the two palettes of k colors. A B-color used at x cannot map to an A-color used at x, and likewise for y. The four types on B (both, x-only, y-only, neither) have neighborhoods respectively A-neither, A-not-x, A-not-y, and all A. Hall's marriage theorem reduces to the four inequalities: |B_x intersect B_y| <= k-|A_x union A_y|; |B_x| <= k-|A_x|; |B_y| <= k-|A_y|; |B_x union B_y| <= k-|A_x intersect A_y|. Indeed any subset containing a neither-type color has full neighborhood; otherwise the possible unions of nonempty type neighborhoods are one of the four sets just listed (the both-neighborhood is contained in each other restricted neighborhood). For a given neighborhood the worst subset is bounded by the corresponding full type union. These inequalities remain necessary when types are empty, by applying Hall to the stated B sets, whose neighborhoods are contained in the listed A sets. Substitution gives the displayed criterion. A matching of all palette colors is a bijection and glues the edge colorings, since the edge parts share only x,y. Conversely a global coloring restricts to two colorings with no conflicts (identity palette map). Thus the exact spectra of attainable t and u suffice to decide gluing, without enumerating k! named permutations. The degree constraints already hold if Delta<=k. In particular, all pairs of proper side colorings can be glued whenever min(b_x,b_y)<=max(0,k-a_x-a_y) and min(a_x,a_y)<=max(0,k-b_x-b_y), because t and u satisfy the elementary intersection bounds max(0,a_x+a_y-k)<=t<=min(a_x,a_y), and similarly for u.

For side A let r_A=sum_{v in I}(k-d_G(v)), the total interior deficiency. In a proper coloring the number of vertices of I missing any color z, plus the number of its terminal incidences, has parity |I|, because the total number of incidences of z is even. Consequently the number of colors missing an odd number of interior vertices equals a_x+a_y-2t if |I| is even, and k-a_x-a_y+2t if |I| is odd. This number is at most r_A and congruent to r_A modulo 2. Hence we have a necessary upper bound for the first expression or the second, as appropriate, and the same for B. The expression counts actual odd missing-color multiplicities, not merely absent colors. It constrains the overlap spectra using degrees alone.

Saturated-interior reduction (unconditional in graph theory, given the elementary Hall gluing lemma): no non-overfull deletion-critical graph with Delta<=k has a separation as above with r_A=r_B=0. If I and J both have even order, the parity bounds force a_x=a_y=t and b_x=b_y=u; the gluing criterion follows from t+u<=k. If both are odd, t=u=0 and a_x+a_y=b_x+b_y=k, so gluing again follows. If the parities differ, orient A even and B odd. Then a_x=a_y=t and b_x+b_y=k, u=0. If t=0, gluing holds. Otherwise the support has odd size N=|I|+|J|+2 and total deficiency D=2k-(2t+k)=k-2t. The degree sum identity gives 2|E|=k(N-1)+2t, so the whole support is overfull, contradiction. Thus every genuine counterexample reduced to a critical core must have at least one deficient nonterminal vertex for every nontrivial two-vertex separation. This does not exclude all two-vertex separators; it rules out saturated interiors and the universal degree-gluing conditions, not arbitrary positive-deficiency sides. Hall's theorem, palette gluing, parity and degree-sum arguments still need formal graph-level integration.

Verification: reclassify the same 62 critical representatives through order 8 and 165 colorable connected-support controls through order 6 as R16. Enumerate all two-terminal separations on support by component unions, both possible assignments of xy, and exact attainable terminal-overlap spectra using backtracking modulo global palette relabeling (fixed edge ordering; stop only when every cardinality-possible overlap is represented). Independently verify each witness and compare the criterion to explicit bipartite augmenting-path matching; verify all produced glued colorings and per-color parity counts. Also test every pair of realizable abstract four-type count profiles for k=1..5 (4877 cases). Both R16 nonoverfull boundary graphs exercise deficient-interior critical separations. No new finite-order coverage, no proof of general spectrum existence or complete conjecture.

## R18 — Edge-maximal non-overfull graphs and deficiency blocks (second batch 4/8)
R17 passed the host gate. Work at a fixed positive palette k with a simple graph G of maximum degree <= k and no overfull subset at k. Write d(v) for degree, D(S)=sum_{v in S}(k-d(v)), c(S)=number of crossing edges, and q(S)=D(S)+c(S)=k|S|-2e(S). An odd set is tight iff q(S)=k. Every singleton is tight. Even sets cannot be overfull under the degree cap. For two nonadjacent deficient vertices u,v (d<k), adding uv maintains the degree cap, and creates an overfull set iff some tight odd set contains both. Indeed only subsets containing both endpoints gain one edge, so integrality makes the criterion exact. Greedily add allowed edges until maximal; finiteness gives a saturated non-overfull supergraph. If G originally has maximum degree k and is not k-colorable, the extension still has maximum degree k and is not k-colorable by restriction. The order and strict threshold are unchanged. This is a reduction to edge-maximal non-overfull graphs, NOT a claim that the extension remains deletion-critical.

For each deficient vertex v, let T_v be the union of all tight odd sets containing v. By the uncrossing identities from R11, two tight odd sets containing v cannot have even intersection, because that would force every vertex of the intersection to be saturated. Their intersection is odd, hence the union and intersection are tight. Repeated union shows T_v itself is tight and uniquely maximal. If w is deficient and lies in T_v then T_w=T_v: each is a tight set containing the other deficient vertex, so maximality gives equality. Thus the distinct T_v partition the deficient vertices (not necessarily all vertices) into blocks. Distinct T_v have even intersection consisting entirely of saturated vertices: an odd intersection would make their union tight, contradicting maximality. In an edge-maximal graph, every pair of deficient vertices in different blocks is adjacent, or else the edge could be added since no tight set contains both.

Let r be the number of deficient vertices and D their total deficiency. For a nonempty block with b deficient vertices in its maximal tight set T, the cut contains at least b(r-b) edges, since every deficient vertex outside T is adjacent to every deficient vertex inside T. Since D(T)+c(T)=k and D(T)>=b, we have

    r <= b(r-b+1) <= D(T)+b(r-b) <= k.

The first inequality follows from b(r-b+1)-r=(b-1)(r-b)>=0. If there are no deficient vertices, r=0 trivially. Moreover D(T)<=k-b(r-b)<=b(k-r+1); the second inequality has nonnegative difference (b-1)(k-b). Summing over the disjoint deficient blocks gives

    r <= k,   D <= r(k-r+1) <= floor((k+1)^2/4).

The final inequality is the integral quadratic maximum (or square completion). On odd order n, non-overfullness forces D>=k; if D>k at least two deficient blocks are necessary, since a single tight set has deficiency <=k. Thus a hypothetical counterexample has an edge-maximal supergraph with at least n-k saturated vertices and at least (kn-floor((k+1)^2/4))/2 edges. These bounds apply to that supergraph and not necessarily the original critical core. For k>=2 the deficiency upper bound is sharp even within the strict order range among general graphs: take the disjoint union of K_{k,k} and K_r, r=floor((k+1)/2). Only clique vertices are deficient and they are all adjacent, so maximality follows from the degree cap. A proper k-coloring is given on both components by endpoint label sum modulo k, with bipartite sides labeled 0..k-1 and k..2k-1 and clique vertices labeled 2k..2k+r-1. Its deficiency is exactly r(k-r+1)=floor((k+1)^2/4), and 2k+r<3k. This example need not be connected, so it does not establish sharpness for connected counterexamples.

Checks: use all verified representatives through order eight at maximum degree, plus all strictly larger palettes up to n-1 for orders <=6. Independently compare each initial admissible missing edge's tight-set criterion to recomputing all subset densities; greedily extend; independently recount edges, degrees, density and maximal blocks; verify a proper coloring of each resulting positive control and its restriction. Check both non-overfull boundary examples from R16 at k=3. Check sharpness constructions for k=1..40 using explicit coloring and degree maximality. No additional exhaustive order or formal theorem promotion is claimed. At the batch boundary, formalize edge addition, even-intersection deficiency, finite tight union, block partition/cross adjacency and the summation bound. The main remaining difficulty is excluding class-two saturated graphs under n<3k; high deficiency bounds alone do not prove that claim.

## R19 — Tight-set contraction and four-vertex multigraph factorization

Let G be simple, with maximum degree at most k, and with no overfull subset at palette k. Let S be proper, odd, |S|>=3, and tight: e(S)=k(|S|-1)/2. Contract S to z, remove internal edges, and retain every other edge occurrence (parallel edges are allowed). The degree of z is c(S)=k-D(S)<=k; all other degrees are unchanged. For an odd quotient vertex set T containing z, write U=(T\\{z}) union S, with original vertex labels restored. Then |U|=|T|+|S|-1, and e_G(U)=e_{G/S}(T)+e_G(S). Thus the two odd-set slacks are exactly equal. Sets not containing z retain their slack as well. Even sets obey the degree-capacity bound in both graphs. In fact, given tightness, the quotient and the original have identical slack for these expanded sets, not necessarily for arbitrary sets partially intersecting S.

Coloring equivalence: In a proper k-coloring of the internal graph, all k color classes have exactly (|S|-1)/2 edges, so each misses precisely one vertex of S. The missing-color sets at different vertices partition the palette. The number of crossing edges at each v in S is at most k-d_S(v), the size of its missing set. A quotient coloring uses distinct colors for its crossing edges at z. Injectively assign those colors to distinct missing colors at the corresponding endpoints in S, then extend the injection to a permutation of the full finite palette. Apply it to the quotient coloring and combine with the internal coloring. Conversely, restriction of an original coloring to S makes each color miss exactly one vertex there; hence no color can appear on two crossing edges, and the remaining edge colors give a proper quotient coloring. This proves equivalence, even for parallel crossing edges. No assertion that all loopless non-overfull multigraphs are class one is used.

Four-vertex multigraph lemma: pad with isolated vertices to order four, let m_ij be the multiplicity of ij. Distinct edges are disjoint only if their vertex pairs are opposite. Give each opposite pair its own disjoint palette of size max(m_ij,m_kl), pairing occurrences arbitrarily. This is optimal because a color cannot be shared between the three opposite-pair groups. Its number of colors is the sum of three maxima, equivalently the maximum over eight choices of one member of each opposite pair. Each of the eight triples is either a star or a triangle, so the optimum equals max(maximum degree, maximum triangle edge count). Non-overfull at palette k and degree at most k therefore suffice. This argument handles zero multiplicities and orders below four.

Minimum-order reduction: assume Vizing's theorem and the conjecture for all smaller orders. A proper tight odd set S of a minimum-order counterexample G with n<3k has G[S] k-colorable: if its maximum degree is <k, use Vizing; otherwise its order is smaller and still <3k, and it inherits non-overfullness. Its quotient has order n-|S|+1<n, maximum degree <=k and no overfull subset. If simple, the identical smaller-order/Vizing argument applies. If quotient order <=4, the multigraph lemma applies instead. In either case gluing contradicts the counterexample. Thus every proper nontrivial tight odd set must leave at least four outside vertices and at least one outside vertex adjacent to two or more vertices in S. Since |S|>=k, any such set also forces n>=k+4. This is a restriction on minimum-order counterexamples, not on all critical graphs or arbitrary saturated extensions. The full vertex set, if tight, is excluded from contraction because it does not reduce the internal order. A graph without proper nontrivial tight sets is not addressed.

Exact verification: all R05/R10 representatives are visited, all 2,513 proper nontrivial tight sets of the positive-degree non-overfull graphs are processed, all odd quotient sets checked against expanded original sets, and both directions of color transport are tested. The four-vertex formula is independently compared with exact backtracking for all 4^6 multiplicity vectors in {0,1,2,3}^6, including overfull instances. Boundary controls: Petersen-minus-vertex has no proper nontrivial tight set; adding one isolated vertex gives an internal obstruction; the R16 13-vertex gadget has four quotient obstructions (two simple and two nonsimple). All are outside the strict threshold. R19 is a Python-only candidate, with no formal promotion. Its integrated stage was replayed using the host's actual R11 rows, while earlier stages remain unchanged and passed in R18. A full uninterrupted R19 run is deferred to the ordinary dashboard invocation, not replaced by the isolated check.

## R20 — Star-quotient Hall extension and cyclic deficiency reduction (second batch 6/8)
R19 passed the complete remote gate. For a proper tight odd set S, let B=V\S, t=|B|, F=G[B], m_v the number of edges from v into S, c=sum m_v and D=k-c=D(S). In the quotient the only possible multiple edges are the m_v edges to the contracted vertex. Assume d_F(v)+m_v<=k and c<=k. Given any proper k-coloring of F, let P_v be the colors used at v. Assign distinct colors to the c labeled port occurrences from their free lists [k]\P_v. By Hall's marriage theorem this is possible exactly when for every nonempty subset U of port-bearing vertices,

    m(U)+|intersection_{v in U} P_v| <= k.

Indeed any subset of occurrences with support U has the same union of free lists as all occurrences at U, and the latter has largest demand m(U). The criterion is exact for a fixed exterior coloring, not for every possible coloring simultaneously. An augmenting-path implementation independently checks Hall and outputs explicit port colors. For singleton U the degree cap suffices. For general U let h be the common-color count. Each common color is a matching covering U, so h<=min d_F(v); if |U| is odd, h<=|cut_F(U)| since each common color crosses U at least once; if a=|U|-floor(t/2)>0, each common color uses at least a internal edges of U (a matching covering U has at most floor(t/2) edges), so h*a<=e_F(U). Define B(U) as the minimum of these applicable bounds, using integer division for the last. If m(U)+B(U)<=k for all U, every proper exterior coloring extends. Failure of a fixed coloring implies some U of size >=2 with every d_F(v)>=D+m(B\U)+1. A simple disjoint-palette alternative applies whenever the exterior can be colored in D colors.

Stronger explicit deficiency construction: for t>=3, D>=t-2, and a k-colorable F, the star quotient is k-colorable. If k<t, c<=1; any exterior coloring extends by a free color at the single port, if present. If k>=t, label the exterior vertices 0,...,t-1, assigning two distinct port-bearing vertices labels 0 and 1 whenever at least two exist. Color edge uv by (label(u)+label(v)) mod t. At a vertex with label i this color map is injective and omits 2i mod t. For two chosen vertices, the omitted colors 0 and 2 are distinct because t>=3. Any U consisting of all port-bearing vertices and containing at least two therefore has at most t-2 common colors. Hence m(U)+h<=c+t-2<=k. For a proper nonempty subset of the port-bearing vertices, m(U)<=c-1 and h<=t-1, so the same bound holds. Singleton U obeys the degree cap, covering also the case of just one port-bearing vertex. Hall gives the distinct port colors. This construction works for both parities of t, including t even where a minimum-palette complete-graph coloring can be unsuitable.

Minimum-order consequence (conditional on Vizing and the smaller-order conjecture): G[S] and F both have proper k-colorings, by the same argument as R19. If D(S)>=t-2 and t>=3, the new construction colors the quotient and R19 glues it with the internal coloring, contradicting noncolorability. By R19 t>=4 in a minimum-order counterexample. Thus every proper nontrivial tight odd S satisfies D(S)<=n-|S|-3, or |S|+D(S)<=n-3. This applies in particular to a minimum-order counterexample chosen edge-maximal as in R18; every proper nontrivial maximal deficient block with b deficient vertices satisfies |S|+b<=n-3. Since |S|>=k, a block with b deficient vertices forces n>=k+b+3 (and |S|>=k+1 for even k). This is a restriction, not a proof that such blocks cannot exist. The full tight vertex set and singleton blocks are not reduced by this argument.

Verification: process all R19 positive-degree non-overfull representatives and exactly the same 2,513 proper tight subsets, using independently computed minimum exterior colorings rather than the original coloring restriction. Verify the structural common-color bounds, compare the grouped Hall test to independent augmenting paths and check the resulting edge coloring. When the initial coloring fails, run exact quotient coloring search; this distinguishes an unsuitable exterior coloring from genuine obstruction. Also construct the cyclic deficiency coloring on every applicable quotient, with explicit port assignment. Independently exhaust 64 simple four-vertex exteriors times 3^4 multiplicity profiles; skip zero palette and overfull controls (340), verify the remaining 4,844 cases. Include the exterior matching with edges 02,13, one port each at 0 and 1, k=2: assigning both edges color 0 prevents extension, while distinct colors permit it. Replay all three R19 boundary graphs, including four genuine quotient obstructions in the 13-vertex gadget. No finite-order increase, no new Lean certification. Hall, cyclic arithmetic and the graph-level transport still require Lean consolidation.

## R21 — Balanced missing colors and small regular completion (second batch 7/8)

R20 passed the uninterrupted host gate. Let G be simple, n=|V|, maximum degree <=k, k>0, and D=kn-2|E|. A proper k-edge-coloring can always be balanced so that its color-class sizes differ by at most one: if colors a,b have sizes differing by at least two, the union of their matchings has a component (alternating path) with one more a-edge than b-edge. Swap those colors on that component. The integer potential sum of squared class sizes decreases by 2(|M_a|-|M_b|-1)>0. Repeat until balanced. The counts of vertices missing each color consequently have common parity n mod 2, sum D, and differ by at most two.

Color-dependent completion theorem: let q>=max_v(k-d(v)), kq>=D and n+q even. There exists a loopless k-regular multigraph H containing G as an induced subgraph on the original vertices, with exactly q added vertices, and a proper k-coloring of H, if and only if G is k-colorable. Forward direction is restriction. For reverse direction, balance the coloring. Each color misses at most q vertices: if a missing count exceeded q, common parity implies it is >=q+2, and all others are >=q, contradicting D<=kq. Construct the bipartite incidence graph with left vertices v and right vertices colors a, an edge va exactly when a is missing at v. Maximum degree <=q. Properly q-edge-color this bipartite graph with labels of new vertices. The elementary incremental proof uses alternating components: for an uncolored edge uv with free labels a at u and b at v, if a!=b, swap a,b on the component containing u; v cannot belong to that component because an alternating path from u to v would have even length despite their opposite bipartition sides. Assign label b. Now attach v to new vertex j with original color a when incidence va has label j. At each original vertex, these new neighbors are distinct, and each new vertex receives at most one edge of any original color. For color a the number of new vertices not yet covered is q minus its missing count, nonnegative and even; pair these arbitrarily using new-new edges of color a. All color classes become perfect matchings, hence H is k-regular. Parallel edges are possible only between new vertices. Their total count is (kq-D)/2, so H is simple whenever kq-D<=2. This is an existence equivalence for a suitable completion, not a claim that every completion is colorable.

Independent one-vertex regularization: if n is odd and D=k, attach k-d(v) edges from each original v to new z. The resulting H is k-regular and is non-overfull iff G is non-overfull: each odd set in H or its complement omits z (H has even order), and its cut equals k|A|-2e_G(A). It is simple exactly when max deficiency <=1. Its proper k-colorability is equivalent to that of G, since every color of G must miss precisely one vertex (all color classes attain odd-order capacity). This construction needs no coloring assumption.

Independent two-vertex regularization: suppose n,k even, D<=2k, and G non-overfull. Add a dummy vertex to G adjacent once to each odd-degree vertex. The augmented graph is Eulerian in each component; orient closed Euler trails and discard dummy edges. In the resulting orientation of G, divergence b(v)=outdeg-indeg is 0 at even-degree vertices and +/-1 at odd-degree vertices. Since k is even, b(v) and deficiency a(v)=k-d(v) have the same parity, |b(v)|<=a(v), and sum b=0. Split each deficiency into x(v)=(a(v)+b(v))/2 and y(v)=(a(v)-b(v))/2. Attach x(v) edges to new vertex X and y(v) edges to new Y; add k-D/2 parallel edges XY. Both new vertices have degree k; originals are saturated. For odd set containing neither new vertex, its cut is k|A|-2e_G(A)>=k. For both new vertices use its complement. For a set A union {X} with |A| even, its cut is k+c_G(A)-sum_{v in A}b(v)>=k, since the sum of divergences is net oriented flow through the cut, whose absolute value is at most c_G(A). Same for Y with opposite sign. Thus all odd-cut bounds survive independently of coloring. If max a<=2 and 2k-2<=D<=2k, all added edges are simple. Consequently a proof of the regular simple subclass at order n+2 would settle such G whenever n+2<3k, by restricting a coloring. This is not smaller-order induction and does not assert that regular non-overfull graphs are automatically colorable. The odd-degree case of this orientation argument is not established. No use of this reduction outside its parity and deficit hypotheses.

Verification: replay every positive-degree non-overfull atlas representative through order eight, independently construct and check balanced colorings, missing incidence labels and regular completions. Test both direct completions separately using explicit edge lists and every odd subset, and independently verify restriction of any computed direct-two coloring. Include fixed-palette controls at k=2,4 across all degree-admissible four-vertex graphs; an unbalanced initial coloring and exact two-vertex budget control; Petersen-minus-vertex as a noncolorable non-overfull direct-one control whose regular completion is Petersen and remains noncolorable (outside the threshold). These are exact Python checks, not Lean proofs. At batch boundary formalize the potential decrease, alternating-component parity, incidence-label transport, and cut identities. Full R20 host gate passed; R21 new standalone/integrated stage replayed separately against the actual R11 host rows; earlier stages and full Lean gate unchanged.

## R22 — Second batch boundary: Lean consolidation (8/8)

R21 completed the full Python-only host gate. BatchTwo.lean adds 30 named theorem candidates, for 72 audited declarations in total. No previous proof body, certificate, dependency pin, or full verification gate was modified. A single targeted Mathlib.Data.Fintype.EquivFin import supports edge numbering.

* R15: IncidenceRelabel carries vertex and edge equivalences preserving incidence. Prove common-vertex conflict equivalence, proper-coloring transport in both directions, degree and maximum-degree preservation, induced-set edge cardinality preservation via subtype injections, and overfull-witness preservation. The representative_converse theorem takes coverage and classification as explicit premises; it does not assert that the external atlas has been replayed in Lean. Independently, finite_converse_four proves all orders n<4 by testing the entire vertex set: absent overfullness, m<=k floor(n/2)<=k, so numbering every edge with a distinct color suffices. This theorem has no Vizing or coverage premise.
* R16/R17: prove a two-part graph coloring gluing theorem with cross-conflict compatibility explicit, and the arithmetic obstruction for separator overlaps. Full Hall compatibility and Kempe gluing remain open formalization tasks.
* R18: prove maximal non-overfull extension existence using finite edge cardinality and Nat.find, prove the exact edge addition density obstruction in terms of a tight subset (no parity premise needed), and prove the resulting reduction of the full conjecture to maximal non-overfull graphs. The deficient-block count and quadratic estimate are proved from their explicit numerical premises, not from an assumed graph-level block decomposition.
* R19/R20: prove the four-vertex opposite-edge multiplicity identity, the contraction capacity and density arithmetic, and the cyclic port capacity inequality. Labeled multigraph construction, actual Hall assignments, and graph-level contraction color gluing are still to be formalized; the scalar formula alone is not a formal proof of the multigraph coloring theorem.
* R21: prove strict decrease in the balancing potential for a specified exchange, the mixed-cut lower bound given the orientation identity and cut flow bound, and the new-new edge budget. Alternating path existence, incidence labeling and the full regular-completion construction remain unformalized.

Independent Python controls replay all labeled graphs of order 0 through 3, all vertex permutations on those graphs, and bounded exact arithmetic for the new scalar lemmas. The integrated R22 control passed. Earlier gates were confirmed by the actual R21 host log and are retained; the entire cumulative Python suite was not rerun locally. The unchanged full verification gate was attempted locally and stopped at missing Lake before compilation. All 30 new proofs are candidates pending the host run; no new formal result is promoted. Full conjecture remains open in this project.

## R24 — Blockwise matching induction (third batch candidate 1/8)

### Certified checkpoint
R23 repaired R22's conditional rewriting proofs and passed the full host gate on 2026-12-07: 72 audited named declarations, including `finite_converse_four`; 1991 jobs, no compiler warnings, all earlier exact checks passed. This establishes unconditional orders 0–3, not the entire computational range 0–8.

### General-order density localization
Let H be simple with maximum degree at most l. Suppose its edge set splits into parts A and B whose supports meet in at most one vertex x. Then H has no l-overfull subset iff neither part does. Necessity is monotonicity. For sufficiency consider an odd vertex set S (even sets are automatically bounded by the degree cap). If x is absent, the parts are disjoint on S and the sum of their floor-half capacities is at most floor(|S|/2). Isolated vertices can only enlarge the capacity. If x is present, put a=|S intersect V(A)| and b=|S intersect V(B)|, so the union has size a+b-1. The sum of the two floor-half capacities is at most floor((a+b-1)/2), except when both a,b are even. In that exceptional case remove x on both sides; their odd subsets have capacities l(a-2)/2 and l(b-2)/2. Restoring all edges at x adds at most l in total by the global degree cap. The sum is therefore at most l(a+b-2)/2 = l floor((a+b-1)/2). The argument also applies if the union is even and S contains isolated vertices, using the even-set degree bound. Recursing at cutvertices and across disconnected components proves the equivalence for all blocks (including bridges). No external graph-coloring theorem is needed for this density statement.

### Palette gluing and induction
If all blocks admit proper l-edge colorings, recursively glue their colorings at each cutvertex x. The color sets used by already glued parts and the new part have cardinalities equal to their local degrees at x; their sum is at most l. Map the new part's used colors injectively to unused colors, then bijectively extend this injection to the full palette. This changes no conflicts inside the new part. Hence H is l-colorable iff every block is. In a graph G of degree k, choose a matching M covering all degree-k vertices and put l=k-1, H=G-M. If every block of H is non-overfull at l, and each block has degree <l, or order <3l when its degree is l, or is bipartite, then G is k-colorable conditional on Vizing's upper bound and the smaller-degree conjecture. Degree at most one can be colored directly. Bipartite blocks require neither premise: insert edges one by one, choose a missing color at each endpoint, and if the colors differ swap them in the alternating component of the first endpoint. The endpoints cannot be in the same alternating component, since a path between them would have even length (its first and last colors differ) while they lie in opposite bipartition classes. This frees a common color. A non-overfull degree-two block is bipartite because an odd cycle would be overfull at palette two. Therefore the new bipartite criterion removes the degree-two residual threshold obstruction. Safe matching existence remains the main open step; a coloring supplies such a matching but cannot be used as an unconditional existence proof.

### Verification and controls
The checker reconstructs each R12 matching candidate, independently splits residual edges, compares direct odd-subset density with block density, and verifies new coloring witnesses after actual permutations. It replays 117769 candidates (same order-eight sampling restriction as R12), 93406 degree-saturating density comparisons, 896 overfull residuals, 92510 safe residuals, 91686 old component steps, 92379 block steps, 92510 extended steps. New steps: 693 via blocks and 131 more via bipartiteness; 824 independently checked coloring witnesses including 3278 palette glues and 4193 constructive bipartite leaf colorings. All 86 former unresolved representatives recovered, 76 by blocks and 10 more by bipartiteness. The two 10-vertex k=4 controls explicitly exhibit a nonbipartite residual split at cutvertices and a biconnected bipartite residual, respectively, where the former component criterion fails. Petersen-minus-vertex outside the strict threshold still has zero safe matchings among eight degree-saturating matchings. These controls prevent confusing a failed inductive sufficient condition with noncolorability. The new integrated gate cross-checks the previous R12 and R15 coverage counts, validates the fixed ledger and remains read-only. Previous Python gates and all Lean files are preserved. Local new stage passed using host coverage rows; full cumulative run not repeated locally. Formalization of recursive block splitting, density and palette gluing, and the constructive bipartite coloring proof is scheduled for the next certification boundary; no new theorem promotion now.

## R25 — Color-independent weighted safe matching (third batch candidate 2/8)

R24 passed the host Python gate. Given a simple graph of maximum degree <= k, k>0, non-overfull at k, put h(S)=(|S|-1)/2 and t(S)=kh(S)-e_G(S) for odd S. For any matching M define X_M(S)=h(S)-|M intersect E(S)|. Safety is equivalent to saturating all degree-k vertices and X_M(S)<=t(S) for every odd S (the residual has degree <=k-1, so even sets are automatic). This is R11's inequality, now used without input coloring.

Constraint reduction: for a matching saturating all degree-k vertices, let a be their number in S. At most n-|S| of them can be matched outside, so |M intersect E(S)| >= max(0,ceil((a-(n-|S|))/2)). Any constraint already implied by this is automatic. For odd S,T, X_M(S)-X_M(T) <= |S symmetric difference T|/2: internal edges counted in T but not S use distinct vertices of T\S. Thus t(S)>=t(T)+|S symmetric difference T|/2 makes S redundant if T is enforced. In even regular graphs all saturated matchings are perfect; complementary odd sets have equal slack and X, so keep only one. Process in increasing slack and retain only nonautomatic, nondominated constraints; every discarded constraint is implied by saturation or a retained constraint. Retained tight sets are enforced separately.

Weighted sufficient theorem (arbitrary n): let F be the retained positive-slack family. If sum_{S in F} t(S)/(t(S)+1) < k, a safe matching exists. Proof uses Edmonds' matching polytope theorem (external result, see https://math.mit.edu/~goemans/18453S17/polyhedral.pdf, Theorem 3.15; also https://lemon.cs.elte.hu/egres/open/Edmonds%27_matching_polytope_theorem). The vector x_e=1/k meets every degree and odd-set constraint, so it is a convex combination of matchings. Every positive-weight matching saturates every degree-k vertex and achieves X=0 in every tight odd set, because these inequalities are tight in expectation. For any odd S, E[X_M(S)]=t(S)/k. Let P(M)=sum_{S in F} X_M(S)/(t(S)+1). The mean is (1/k)sum t/(t+1). A violating retained soft constraint contributes at least one to P; all terms are nonnegative. Hence any matching in the saturated/tight face with P<1 is safe. Minimize P by maximizing a linear sum of integer weights on edges (common denominator lcm(t+1)), lexicographically after saturated-vertex count and tight-set internal edge count. A subset DP gives the exact optimum, without using an input coloring, external solver or floating-point arithmetic. The strict inequality is sufficient only, and even when it fails the optimizer may find a safe matching. If it does not, enumerate matchings directly as a fallback; failed optimization alone does not certify nonexistence. A larger-scale implementation can use general weighted matching algorithms but that is not implemented here.

Computational replay: all 13,324 eligible non-overfull representatives through order 8, using only edges for selection. Independently verify the chosen matching, every odd constraint, residual degree/density, block induction criterion, and a proper coloring of the residual followed by extension. 13,320 satisfy the sufficient slack bound and all 13,324 have a safe optimizer output (four degree-three order-eight equality cases explicitly recorded; optimum penalty zero). The reduction processes 1,626,606 odd constraints: 1,621,018 automatic, 858 dominated, 16 complementary duplicates, 1,610 retained tight and 3,104 retained soft; 432,113 DP states. Verify constraint equivalence and objective lower bound on all degree-saturating matchings among the 53,766 exhaustive candidates through order seven, and on chosen order-eight matchings. No fallback needed in eligible range; Petersen-minus-vertex boundary has 134 matchings, eight degree-saturating, none safe and fails sufficient bound. No coverage extension beyond order eight; no Lean promotion. At next consolidation formalize the Lipschitz bound, complement identity, saturation lower bound, weighted-average sufficient criterion, and explicit matching DP soundness; Edmonds' decomposition is still an external mathematical premise, not a new Lean axiom. R23's 72 audits and order <=3 theorem remain unchanged. New R25 integrated stage separately checked against R24 host rows, not full cumulative local replay.

## R26 — Fractional face extraction (third batch candidate 3/8)

R25 host verification passed. Let x be the constant edge vector 1/k of a non-overfull simple graph of maximum degree at most k>0. By Edmonds' matching polytope theorem (external premise as in R25), x belongs to the matching polytope. Let F be the face defined by saturation of all degree-k vertices and equality of all tight odd-set inequalities. Let M be *any* matching in F, without assuming G is colorable. For odd S write h=(|S|-1)/2, t=kh-e(S), X=h-|M intersect E(S)|. Set

    lambda = min({1/max(2,k)} union {(k-d(v))/k : v unmatched by M}
                 union {t(S)/(k X(S)) : S odd, X(S)>0}).

Every quantity in this finite minimum is strictly positive: an unmatched vertex is deficient, and X>0 excludes tight sets. Thus 0<lambda<1. The vector y=(x-lambda*1_M)/(1-lambda) has nonnegative coordinates, degree sums at most one and every odd-set sum at most h. Indeed, for lambda=a/b use denominator k(b-a); edge numerators are b-ka*1_{e in M}; the vertex slack numerator is b(k-d(v))-ka*1_{v unmatched}; the odd-set slack numerator is bt-kaX. These are nonnegative by the chosen minimum. This is a graph-independent algebraic proof of feasible extraction. Equalities defining F persist in y. Consequently every matching in F appears with positive weight in some convex decomposition of x, using the matching polytope theorem on y. In particular x is in the relative interior of F (equivalently it is a positive convex combination of all its vertices, by averaging these decompositions). The cap 1/max(2,k) ensures normalization even at k=1.

Let P be R25's nonnegative weighted penalty on retained positive-slack constraints, with uniform mean mu=(1/k) sum t/(t+1). Every unsafe matching in F has P>=1. Extract any matching M with P(M)=p; the remaining fractional vector has expected penalty mu'=(mu-lambda*p)/(1-lambda), because P is affine in edge incidence. If mu'<1, a safe matching exists, with no pre-existing coloring. Choosing a maximum-penalty face matching gives mu'<=mu; if P is nonconstant on F, min P<mu<max P by positive extraction of the extrema. Thus mu=1 and nonconstancy imply existence; equivalently if no safe matching exists and mu=1, then P is identically 1 on F. This gives a rigidity condition, not a proof that every graph below the strict threshold meets it. A finite weighted matching DP maximizes P lexicographically after saturation and tightness; it is independent of a known edge coloring. The existing minimizing DP verifies safety and the residual independently. The maximum is not needed for soundness of the sufficient criterion; any witness attaining a sufficiently high penalty suffices.

All 13,324 eligible non-overfull representatives through order eight satisfy the improved sufficient inequality. All four R25 equality exceptions now have an actual fractional guarantee: original means 1, maximal penalties 2,2,5/2,5/2, lambda=1/3, residual means 1/2,1/2,1/4,1/4. 2,238 strict average improvements; 1,626,606 odd-set inequalities, 182,444 edge rows, 105,241 degree rows, 432,113 max DP states and 28,700 independent face-matching checks through order seven. 160 deterministic sampled eligible graphs of orders 9–12 all satisfy the new criterion, but this is NOT exhaustive extension of coverage. Three additional explicit out-of-range disjoint-union controls exercise old means above one: 11/9 -> 2/3 and 17/12 -> 19/20 succeed; 2 -> 1 remains inconclusive despite a safe matching. Petersen-minus-vertex boundary has constant penalty 1 on its face, lambda=1/6, residual mean 1, and no safe matching as established by R25. These are exact rational calculations, not new Lean audits. The new stage passed integrated verification against actual R25 host R15 rows and the R25 ledger. Prior checks and the R23 72-audit baseline are unchanged; full cumulative replay was not repeated locally. Next formalization: extraction numerators, positivity, affinity, strict extrema, equality rigidity, and the strengthened criterion conditional on a matching-polytope decomposition theorem. The general matching existence problem and the residual threshold strip remain open.

## R27 — Minimal residual overfull witnesses (third batch candidate 4/8)

R26 passed the uninterrupted host Python gate. This revision follows an independent structural route to improving R25's sufficient inequality, rather than assuming a coloring or relying on the R26 extraction. Fix a non-overfull simple graph G with degree bound k>0, a matching M saturating every degree-k vertex, and H=G-M with degree bound l=k-1. If H is overfull at l, select an inclusion-minimal overfull vertex set S. It is odd, |S|>=k (by simplicity), and q(S)=e_H(S)-l(|S|-1)/2 is a positive integer.

Pair deletion: for distinct u,v in S, S\{u,v} is a proper odd subset and hence non-overfull. Subtract its edge count from that of S to obtain d_{H[S]}(u)+d_{H[S]}(v)-1_{uv in H} >= l+q(S). Thus every pair's incident edge count is at least l+1. A graph-only upper bound is min(l,d_{G[S]}(u))+min(l,d_{G[S]}(v)). A second upper bound is d_{G[S]}(u)+d_{G[S]}(v)-1_{uv in G}-r, where r counts forced distinct internal matching edges touching the pair: each degree-k vertex whose neighbors all lie in S must be matched internally; if both pair vertices are forced, their matching edges must be distinct unless uv is an edge. Therefore r=1_{u forced}+1_{v forced}-1_{u,v forced and uv in G}. If either upper bound is <=l for any pair, S cannot be a minimal overfull witness for any degree-saturating M. This prunes a constraint without choosing M.

Connectivity: H[S] must be connected. Otherwise its components are proper, and the sum of their floors is at most floor(|S|/2), contradicting overfullness. It has no cut vertex x: partition its edges into two proper induced sides A,B with only x in common. Their orders have the same parity since |S| is odd. For odd A,B, the floors sum to floor(|S|/2), contradicting overfullness. For even A,B, delete x from each; the two proper odd sets have at most l(|A|-2)/2 and l(|B|-2)/2 edges respectively, and the remaining d_H(x)<=l edges give at most l(|S|-1)/2 in total. Thus H[S] is biconnected (at least three vertices), so G[S] is also biconnected. Discard S if G[S] is disconnected or disconnected after any single vertex deletion.

Retain only odd sets satisfying these necessary conditions and R25's automatic degree-saturation and edge-count tests. Any bad residual must have a minimal witness among these candidates. Apply R25 Lipschitz domination to this new family, in increasing slack; it is sound because any omitted candidate is implied by a retained one. Enforce the original R25 tight equalities as well when optimizing on the fractional face; this retains the same face regardless of pruning. Then the R25 weighted sufficient theorem applies to the new positive-slack family, conditional on Edmonds' matching polytope theorem. Its bound is not claimed to dominate the former family universally: removing a structural candidate can change which other candidates dominate each other, and complement duplicates are not separately pruned here. Use either sufficient criterion (or R26) when applicable. No reliance on input coloring; the exact DP selects a degree-saturating matching on the tight face and its actual residual is independently checked.

Overlap restriction: for any odd S put q(S)=e_H(S)-l(|S|-1)/2, allowing negative values. Let A,B be distinct inclusion-minimal overfull sets, I=A intersect B, P=A\B, Q=B\A, U=A union B, R=V\U. If |I| is odd then q(I)+q(U)=q(A)+q(B)+e_H(P,Q) and q(I)<=0, so q(U)>=q(A)+q(B)>=2. If I is nonempty even, P and Q are proper odd subsets; the degree-deficiency identity gives q(P)+q(Q)=q(A)+q(B)+sum_{v in I}(l-d_H(v))+e_H(I,R)>0, contradicting minimality. Thus distinct minimal witnesses are disjoint or intersect in an odd number of vertices. Since each has at least k vertices, no three can be pairwise disjoint under n<3k. The odd-intersection case is genuinely possible: take two copies of K6 minus a perfect matching, subdivide an edge in each copy with the same new vertex x, and add a cross-edge between two vertices of degree four in different interiors. This graph has n=13, k=5, is non-overfull at k and is within the conjecture range. Remove the cross-edge (saturating both degree-five vertices). Each seven-vertex side has residual excess one at l=4, every proper odd subset has nonpositive excess, and the union has excess two. The checker independently verifies these claims. A K5 with a pendant edge gives a separate minimal excess-two witness after removal of the pendant edge. Both controls are colorable at their original palette, so bad matching choice is not noncolorability. The Petersen-minus-vertex boundary still has no safe matching.

Exact replay over all 13,324 eligible non-overfull representatives: 1,626,606 odd sets; 1,609,413 capacity eliminations, 11,605 additional saturation eliminations, 1,157 pair-bound eliminations, 25 separator eliminations, 4,406 candidates, 219 further dominance eliminations. The retained positive-slack family totals 2,725 vs 3,104 in R25. The direct bound now holds for all 13,324 (R25 held for 13,320); the four equality cases have means 1/3,1/3,0,0 instead of 1. The new average is smaller in 210 cases and larger in two. All 13,324 selections are independently verified safe. 69,110 matching checks (53,766 exhaustive through order seven plus one selected matching per graph and additional R25/R27 extremal selections at order eight), 44,747 degree-saturating checks, 1,988 unsafe checks, 1,997 minimal witness checks, 31,472 pair inequalities, nine disjoint minimal-witness pairs. The two targeted controls also exercise two odd intersections; 496 additional exact uncrossing identities (240 odd, 256 even) test the algebra without minimality assumptions. Counts include repeated checks where the chosen matching also occurs in exhaustive enumeration. No claim of exhaustive matching coverage at order eight. No new exhaustive graph order or formal promotion; the general existence of safe matchings and the lower-degree threshold strip remain open. The new integrated verification is read-only and cross-checks R15/R25 coverage. Prior gates and R23's 72 certified Lean declarations remain unchanged.

## R28 — Joint penalty thresholds and conditional matching optima (third batch candidate 5/8)

R27 passed the host's full Python-only gate. This revision retains R27's structural candidates and tight face, and strengthens its sufficient bound by exploiting simultaneous contributions to the penalty. For odd S put h(S)=(|S|-1)/2, t(S)=k h(S)-e_G(S), X_M(S)=h(S)-|M intersect E(G[S])|. Let F be the retained positive-slack rows and P(M)=sum_{T in F} X_M(T)/(t(T)+1). The uniform fractional matching x_e=1/k is feasible when G is non-overfull and Delta<=k. Edmonds' matching polytope theorem gives a convex combination of matchings, all saturating degree-k vertices and satisfying tight odd rows. Its expected penalty is mu=(1/k) sum_{T in F} t(T)/(t(T)+1).

For each S in F define

    B_S = sum_{T in F} max(0,t(S)+1-|S symmetric_difference T|/2)/(t(T)+1),
    B = min_{S in F} B_S.

If F is empty, every matching on the tight face is safe, and use B=1 as a harmless convention. Otherwise B>=1 because the T=S summand equals 1. For a matching M violating row S, integrality gives X_M(S)>=t(S)+1. The R25 Lipschitz inequality follows by toggling vertices in the real-valued function (|A|-1)/2-|M intersect E(A)|: each toggle changes it by exactly 1/2 in absolute value. Therefore every T satisfies X_M(T)>=max(0,t(S)+1-|S symmetric_difference T|/2). Consequently P(M)>=B_S>=B for every unsafe matching on the tight face, since R27 ensures at least one retained positive-slack violation for any such matching. Thus mu<B implies safe matching existence, and in any decomposition of x, the total weight of unsafe matchings is at most mu/B. This is a graph-only sufficient criterion at arbitrary order, conditional on Edmonds, without selecting a known coloring or requiring fractional extraction. It weakly dominates R27's criterion mu<1. It does not assert that mu<B holds universally under n<3k.

A further exact improvement: for each S, let C_S be the minimum P(M) among face matchings with X_M(S)>t(S), or infinity if no such matching exists. Then C_S>=B_S; C=min_S C_S is the exact minimum penalty of an unsafe face matching (infinity if every face matching is safe). Replace B by C in the sufficient theorem, interpreting infinity as unconditional safety on the nonempty face. For finite C the same bound on unsafe probability holds. Compute each C_S by an exact finite DP with state (remaining vertices, remaining internal-edge budget of S). The budget is h(S)-t(S)-1. At each state the least free vertex is either unmatched or matched to one of its free neighbors, consuming one budget unit exactly when the chosen edge is internal to S. The lexicographic objective maximizes degree-k endpoint count, then total internal edges in tight rows, then the weighted soft internal-edge count. A row is feasible on the face precisely when the first two objective coordinates attain their respective upper bounds; if so, minimizing penalty is equivalent to maximizing the last coordinate. Each recursive step removes at least one vertex, and these transitions exhaust all matchings subject to the budget. The optimum proof is by induction on the free set size. Exact integer weights use the lcm of t+1. Every finite conditional optimum is independently checked against its actual matching, all original tight constraints and the analytic row bound. Through order seven, exhaustive matching enumeration independently reproduces each row optimum, including infeasibility. The DP is exponential in order; this is not a polynomial algorithm or a universal bound on C.

Exact checks on all 13,324 eligible non-overfull representatives through order eight: 2,725 soft rows, 4,463 ordered joint row pairs, 449 graphs with B>1, 2,725 conditioned optimizations (1,403 infeasible rows, 1,322 feasible rows), 62,849 DP states. In 12,102 graphs all face matchings are safe (includes graphs with no retained soft rows). In one further graph finite C strictly exceeds B. 68,412 matching checks including chosen matchings and conditioned witnesses; 43,346 on the face, 1,515 bad-face checks. Independently exhaustive through order seven: 1,140 eligible non-overfull graphs and 230 soft-row optima. All 13,324 graphs meet both strengthened sufficient criteria and their selected matchings are independently safe. No new exhaustive order, no new Lean audit. The 13-vertex R27 overlap control has mu=5/12, B=1, C=3/2. Two disjoint unions of identical seven-vertex atlas graphs (masks 428145 and 301779, respectively k=3 and k=4) give explicit order-14 controls outside the conjecture range: both mu=1, while B=3/2 and 5/2 respectively. The first has C=3/2 and the second has C=infinity; exhaustive matching checks confirm both. These controls show genuine improvement over R27, not a claim of progress in exhaustive order. Petersen-minus-vertex has mu=B=C=1 and no safe matching, so the strict inequality cannot be weakened. Seven total targeted controls and the Petersen boundary are replayed. Earlier R25/R26/R27 sufficient criteria remain available. Integrated read-only R28 gate passed against actual R27 host R15 coverage rows; all previous stages and the full build gate are preserved. Full cumulative local replay was not repeated. General safe matching existence, the smaller-degree threshold strip and formalization of Edmonds remain open.

## R29 — Critical-support pruning and the degree-four induction strip

R28 host passed, third hybrid batch 5/8. R29 is candidate 6/8. The goal is to address residual noncolorability even when matching removal preserves every odd-set density bound.

### General-order critical-support pruning
Let H be simple, maximum degree at most l, l>=2. Repeatedly let A be the surviving vertex set and P={v in A: d_{H[A]}(v)=l}; delete every vertex having fewer than two neighbors in P. Any l-edge-critical subgraph C (minimal non-l-colorable edge set) has maximum degree l by Vizing's theorem. The Vizing adjacency lemma gives at least two degree-l neighbors of every nonisolated vertex of C: any neighbor gives at least one degree-l neighbor distinct from that neighbor, then applying the lemma to a degree-l neighbor gives another. If the nonisolated support of C is contained in A, each degree-l vertex of C also has degree l in H[A] by the degree cap. Therefore no support vertex of C is removed at this iteration. Induction preserves every such support. In particular an empty final set proves l-colorability, conditional only on Vizing and VAL. If H is nonoverfull and every surviving connected component has fewer than 3l vertices, the degree-l smaller-palette conjecture suffices, applied to any hypothetical critical support; no assumption about colorability of the deleted vertices is needed. The test is a sufficient reduction, not a characterization when surviving vertices remain. Six explicit controls: H is a cycle of order 3l with chords (0,j) for j=2,...,l-1, l=3,...,8; G=H+(0,l). H is a spanning nonbipartite biconnected graph, max degree l, and M={(0,l)} is safe. R24's block size/degree/bipartition test alone does not resolve H; the pruning empties H. Exact coloring verifies the extensions. The atlas experiment independently checks 13,574 graphs at palette their actual maximum degree >=2, including 12,423 empty-support colorings and 200 noncolorable cases in which a deletion-critical support is explicitly preserved.

### Complete critical-profile catalog for the degree-four strip
Assume Vizing and VAL (not yet formalized here). If a nonoverfull subcubic H on <=11 vertices is not 3-edge-colorable, take a deletion-critical subgraph C with nonisolated support of size b. By Vizing its maximum degree is 3. All degrees are 2 or 3: a degree-one vertex can have its deleted edge recolored because the other endpoint has at most two used colors. Let D be the count of degree-two vertices. VAL implies that a degree-two vertex has two degree-three neighbors, and a degree-three vertex has at most one degree-two neighbor. Hence b>=3D. For odd b, nonoverfullness gives D>=3, with D odd by parity. For even b, in a 3-coloring of C minus any edge uv, the missing colors at u and v are disjoint and every color misses an even number of support vertices. Thus D>=2(6-d(u)-d(v)+1). If D=0, any edge gives D>=2, contradiction; if D>0 choose an edge at a degree-two vertex to obtain D>=4. Consequently even b>=12. Odd b<=11 forces b=9 or 11 and D=3. The six degree-three neighbors of the three degree-two vertices are distinct. Relabel these neighbors as (0,1),(2,3),(4,5); label any additional degree-three vertices 6,7; the degree-two vertices are b-3,b-2,b-1. All remaining edges form a simple graph on b-3 vertices with prescribed degrees (2,2,2,2,2,2) and additionally (3,3) when b=11.

The exact generator chooses the later neighbors of the first remaining vertex and recurses on residual degrees. Every labeled graph of the prescribed profile has a unique sequence of choices; invalid residual degrees are pruned. An independent last-vertex count with sorted residual capacities verifies completeness (70 and 4,265 configurations). Two independent exact coloring methods agree: existing MRV backtracking, and enumeration of degree-three-saturating matchings with bipartite remainder (a maximum-degree-two graph is 2-colorable iff it has no odd cycle). Every noncolorable nonoverfull configuration is checked for single-edge deletion colorability. Canonicalization considers all permutations of the three pairs, each pair flip, and any permutation of the two unpaired vertices. Since every isomorphism preserves degree and the three neighbor pairs, these are precisely the relabelings needed. Results: 4 and 72 critical labeled fixed-profile configurations, respectively, grouped into one and two isomorphism types. The order-nine type equals Petersen minus a vertex. Nine further order-eleven configurations are overfull. The exact three patterns are stored in R29.json as direct edges plus the fixed six incidences from make_core. These are fixed-profile counts, not counts of all labeled graphs of orders 9–11.

All three cores have exactly 3(b-1)/2 edges, so a core contained in a nonoverfull subcubic H must be induced: any additional edge among its support would violate density. Consequently a nonoverfull subcubic H on <=11 vertices is 3-colorable iff it contains none of the three catalog cores as an induced subgraph (conditional on the critical-graph premises and the exact finite classification). In a degree-four G with n=9,10,11, a degree-saturating safe matching M yields a 4-coloring precisely when H=G-M avoids those three cores; equivalently M hits every occurrence of the cores in G as a not-necessarily-induced subgraph. In the forward direction, 3-colorability of H prevents containing a core. In the reverse direction the catalog excludes all nonoverfull critical cores. The equivalence concerns extending the fixed matching as a fourth color, not whether G has some other coloring. Safe matching alone is insufficient: adding one nonedge to a critical core between vertices including at least one degree-three vertex yields a degree-four graph whose single added edge is safe, yet leaves a noncolorable core. R29 checks all 155 such single-edge extensions of the canonical representatives including padding by isolates through order eleven. 46 first R27 weighted selections leave a core; graph-only matching enumeration finds a safe core-free selection in each case and verifies the resulting proper 4-coloring. The selected cases are not all graphs of order 9–11, and the general existence of core-free safe matchings in the degree-four strip is not proved. No general-order or finite formal promotion. R29's exact stage was tested locally against host R28 extension coverage rows, rather than repeating every earlier stage. The full host gate remains mandatory. Vizing/VAL and the catalog coverage bridge await Lean formalization.

## R30 — Critical-edge closure and combined induction penalty

**General-order edge pruning (external Vizing and VAL premises).** Fix palette l and a simple graph H with maximum degree at most l. Any non-l-colorable H contains a deletion-critical subgraph C of maximum degree l by Vizing's theorem. Write P(H) for vertices of degree l. For every oriented edge xy in C, VAL requires at least l-d_C(y)+1 neighbors of x of degree l in C, excluding y. These are in P(H), and d_C(y)<=d_H(y). Consequently an edge xy with |(N_H(x) intersect P(H)) minus {y}| < l-d_H(y)+1 cannot belong to C. Every nonisolated vertex of C has at least two major neighbors (VAL applied at a neighbor, together with the major neighbor if the neighbor itself is major). Delete every edge failing either orientation or the two-major condition, recompute degrees and repeat. Every C survives every round, hence the reduced graph is l-colorable iff H is. An empty edge set gives a sufficient coloring criterion. Compared with R29, this retains the current edge set, not merely the possible vertex support.

**Conditional forced-star closure.** Assume a seed edge belongs to C. For every forced oriented edge xy, d_C(y)>=l+1-| (N_H(x) intersect P(H)) minus {y}|. Each forced vertex has degree at least two. If this lower bound reaches d_H(y), every incident available edge is forced. If the number of available major neighbors equals l-d_H(y)+1, all those neighbors must be major in C; a vertex major in C forces its entire available star in H. Similarly if a forced vertex has only two available major neighbors, both stars are forced. Iterate these necessary implications. If the forced subgraph F contains an overfull subset with an edge outside that subset, or has excess at least two on an overfull subset, some proper edge subset of F is already non-l-colorable. This contradicts deletion-criticality of C containing F, so the seed is impossible. This last test removes 39 edges in 19 atlas graphs beyond the local rule, while the local rule empties 648 additional supports relative to R29. The closure uses no coloring oracle; it is conservative and not complete. Exact colorability comparisons and 200 independently extracted critical cores check preservation. In a non-overfull input the forced-overfull test cannot trigger, so this extra deletion result does not directly strengthen the non-overfull residual case.

**Combine safe matching and critical-core avoidance.** Use the R27 retained positive slack family F and all tight odd constraints. For degree four and n<=11, let Q be the set of distinct edge sets of catalog cores from R29 that can arise as an induced subgraph after matching deletion, independently generated by enumerating the necessary internal matching deletions on each 9- or 11-vertex set. Each Q has 3h_Q edges on 2h_Q+1 vertices. A safe residual is non-overfull at 3, so any catalog occurrence must be induced (one extra internal edge would be overfull). Therefore a safe matching leaves a noncolorable residual iff it misses at least one catalog core Q, conditional on the R29 classification and Vizing/VAL. On the saturated tight matching face, define

    P(M) = sum_{(S,t) in F} X_M(S)/(t+1) + sum_{Q} (1 - |M intersect Q|/h_Q).

Each term is nonnegative. Every matching that violates residual density or misses a core while safe has P>=1. Under the uniform fractional point x_e=1/4 and Edmonds' matching polytope theorem, the expected second term for any Q is 1-3h_Q/(4h_Q)=1/4. Hence the sufficient condition

    sum_{(S,t) in F} t/(4(t+1)) + |Q|/4 < 1

ensures a safe, core-free matching and thus a 4-coloring. Exact lexicographic integer-weight matching DP minimizes P without using a prior coloring, and can succeed even if the bound is inconclusive. The method also extends to any finite list of residual critical patterns with edge density (k-1)h on 2h+1 vertices, provided the catalog is complete for the target residual family; without completeness it guarantees only avoidance of the listed patterns. The 155 R29 single-edge controls and 60 deterministic first admissible two-edge extensions (12 for each base/order family) give 215 explicit extensions, 211 strict guarantees, 215 optimum penalties below one, 220 candidate core occurrences of which 219 can actually survive a safe face matching, and 69,661 independently enumerated matchings. This is not exhaustive coverage of degree-four graphs through order eleven. General safe/core-free matching existence, the matching polytope theorem and Vizing/VAL formalization remain open project obligations. No changes to the 72 certified Lean declarations or full build gate. The new integrated stage is checked locally with the successful R29 host coverage records; the previous cumulative stages are preserved and must run on the host.

## R31 — Third hybrid batch Lean consolidation (8/8)
The R30 host log confirms candidate 7/8 passed, including 215 core-free selections, 13,574 critical-edge pruning checks, and all earlier Python stages. R31 adds 39 named Lean theorem candidates, bringing the audit inventory from 72 to 111. No previous theorem body is edited. The full gate and toolchain/dependency configuration are byte-identical.

- R24: disjoint-support and single-cutvertex density capacities, with the two vertex-deleted edge counts and total incident-degree bound explicit. Recursive block decomposition and palette permutation construction remain future graph-level formalization obligations.
- R25: prove actual matching induced-set capacity by coloring the matching subgraph with palette one and applying the already certified coloring soundness theorem. Derive the all-set slack criterion from the actual removal counts and non-overfullness. Prove one-toggle Lipschitz arithmetic and dominance. A finite ensemble of matchings with nonnegative integer weights and a strict weighted-average bound contains a positive-weight good matching. A row-marginal identity gives the exact scaled expected deficit. Integer weights represent rational coefficients after clearing a common denominator; a decomposition giving the appropriate marginals is an explicit premise, not an assumed theorem. Combine the weighted selection theorem with the actual matching extension.
- R26: exact cross-multiplied extraction row inequality for x=1/k and lambda=a/b; residual denominator bk-ak. Prove strict decrease below an equality threshold after extracting a positive-weight higher-penalty point, and finite weighted equality rigidity. Full fractional-polytope feasibility and decomposition remain external obligations.
- R27: select an inclusion-minimal overfull set by the minimum-cardinality principle. Prove a graph-level two-vertex-deletion loss bound using induced-set inclusion, cardinal difference, and the non-overfullness of all smaller subsets. The odd/even uncrossing arithmetic is stated with the relevant cut identities and bounds as hypotheses. The pair-degree interpretation and packing are not asserted independently of those identities.
- R28: prove joint row lower bounds and the weighted sum inequality, then combine with the finite mean witness theorem to obtain a good matching whenever every bad positive-weight point violates a retained row. Coverage of all bad rows and graph-level Lipschitz distances remain explicit inputs.
- R29/R30: prove the subcubic strip profile from parity and neighbor-disjointness bounds; do not formally assert the Python catalog's completeness. Define the major-neighbor set of an actual graph and prove its inclusion under degree-capped supergraphs. An explicit proposition `AdjacencyPremise` states the two orientations of Vizing's adjacency lemma. Using `VizingUpper` and this proposition as hypotheses, filter edges that fail the full oriented inequalities; prove all deletion-critical subgraphs survive and colorability is equivalent before and after this step, including arbitrary iterates. A minimum-cardinality iterate yields stabilization. An empty iterate proves colorability. Full-degree star forcing and proper-overfull forced-set rejection are separately proved. The combined closure algorithm itself is not completely formalized. Finally, prove the actual subgraph-survival iff after matching deletion and the coloring extension when an explicitly complete residual-core cover is hit by the matching.

Independent new controls replay small integer profiles, rational extraction rows, weighted ensemble inequalities, graph-level matching capacity/slack, minimal witness loss, saturated-star and major-neighbor transport, core-removal equivalence and pruning stabilization on all labeled graphs of order at most four (76 graphs including orders zero and one). They are not Lean certificates. The new integrated exact stage compares a fixed separately generated ledger; no writes in verification. Earlier gates passed in the R30 host log and remain mandatory, but were not rerun in full locally. The ordinary full build was attempted locally and stopped at missing Lake. The 39 named additions remain pending compilation/audit. The last certified baseline is R23 (72 audits; finite orders 0–3). Full conjecture and universal safe/core-free matching existence remain open.

## R33 — Disjoint tight deficient-block packing and simultaneous contraction (fourth batch 1/8)

R32 host verification passed, with all 111 named axiom audits and all cumulative exact Python stages. This candidate returns to the R18/R19/R20 saturation and contraction workstream, independent of the weighted matching sufficient conditions. Fix a simple non-overfull graph at positive palette k, with maximum degree <=k, and saturate it by permissible edge additions as in R18. Write r for the number of deficient vertices and D for their total deficiency. The maximal tight odd sets T_v containing deficient vertices partition those vertices into blocks B_i (not a partition of the entire graph). Distinct blocks are completely joined on their deficient vertices.

**Disjoint tight representatives.** Select the maximal tight sets in any order. Subtract each previously selected representative from the current set, successively. The current set still contains its entire deficient block and no other deficient vertex. If it meets a selected representative in an odd number of vertices, R11 odd uncrossing would give a tight union containing two distinct deficient blocks, contradicting maximality of the original T_v. Thus every intersection is even; R11 even uncrossing makes the set difference tight and odd, with the entire original deficient block preserved. This constructs pairwise disjoint tight sets S_i containing precisely B_i among deficient vertices. A singleton block may additionally use its singleton vertex as representative. For a nonsingleton block, |S_i|>=k. If there are other deficient blocks and k is odd, |S_i|=k is impossible: a tight k-set is a clique, so each deficient vertex already has internal degree k-1 and cannot have its required cross-block neighbor. Thus |S_i|>=k+1+(k mod 2) whenever |B_i|>=2 and r>|B_i|. When n<3k there can be at most two nonsingleton blocks.

**Complement incidence refinement.** For a tight representative of size s containing b deficient vertices with total deficiency D_i, the internal complement has A=(s-1)(s-k)/2 edges. The sum of internal complement degrees on B_i equals b(s-k-1)+D_i+sum_{v in B_i} d_out(v). All b(r-b) cross-block deficient pairs are edges. Each complement edge contributes at most one to this sum, except for at most binom(b,2) edges internal to B_i. Consequently

    b(s-k-1)+D_i+b(r-b) <= min(2A, A+binom(b,2)).

This strengthens the plain total-complement-degree bound whenever binom(b,2)<A. It restricts allowable sizes of deficient blocks independently of edge coloring. Also if r>floor(k/2)+1 and there is more than one block, every deficient block is singleton: any 2<=b<=r-1 satisfies b(r-b+1)>=2(r-1)>k, contradicting R18. Hence when D>k and r>floor(k/2)+1 the deficient vertices induce a clique. (D>k precludes a single block.)

**Simultaneous contraction.** Contract any pairwise disjoint family of tight odd sets; retain parallel edge occurrences. The other vertices are singleton parts. Each contracted vertex has degree k-D(S_i). For any odd subset T of quotient vertices, expand to the union U of its parts. The cardinality increase is even, and the eliminated internal edges are exactly k(|U|-|T|)/2. Thus the odd-set slacks are identical, and the quotient has degree <=k and is non-overfull. A proper k-coloring of G restricts to a proper quotient coloring, since each internal tight matching misses exactly one vertex and hence at most one crossing edge of each color is possible at each part. Conversely, given a quotient coloring and proper k-colorings of each part, permute the internal palette of each part independently: crossing colors are distinct at that part, and the free internal colors are disjoint between its vertices with enough at each vertex by the original degree bound. Extend each partial injection to a permutation, leaving the quotient colors fixed. This proves exact colorability equivalence to all factors, including for parallel edges between contracted parts.

**Minimum-order consequences.** Assume Vizing's theorem and take a smallest-order counterexample to the conjecture (or one at fixed maximum degree k, using Vizing for smaller maximum degrees). Its saturated extension is still a counterexample. Every proper induced tight part is k-colorable by minimum order (if its maximum degree is below k use Vizing; otherwise its order is smaller and <3k). Thus every nontrivial proper contraction family with smaller quotient leaves a noncolorable quotient. In particular a quotient on <=4 vertices is impossible by the R19 multigraph formula, and a smaller simple quotient is impossible by the same minimum-order/Vizing argument. These deductions require every contracted part to be proper, not a trivial contraction of the entire graph. If there are two nonsingleton deficient blocks, contract their disjoint representatives and leave t exterior vertices. Necessarily t>=3, so n>=2(k+1+(k mod 2))+3. Within n<3k, this excludes two nonsingleton blocks for odd k<=7 or even k<=4. It does not exclude singleton blocks or a single nonsingleton block.

**Two-star palette reserve.** For two contracted vertices A,B let p be their parallel link multiplicity and P the bipartite multigraph of ports from {A,B} to the exterior. Let L be any valid palette size for the simple exterior graph, e.g. 0 for t<=1, t-1 for even t>=2, or t for odd t>=3 by the R10 cyclic factorization. Then L+p+Delta(P)<=k implies quotient colorability: assign disjoint palettes to exterior, links, and bipartite ports, using the constructive alternating-path insertion proof of bipartite multigraph edge coloring (edge occurrence IDs, not endpoint-pair dictionary keys). This proves another necessary obstruction in the two-block minimum-order case. No assumption that the original graph is colorable is used in the sufficient condition. The test witnesses for the larger internal parts are supplied explicit colorings; the quotient and palette glues are independently constructed.

New exact stage reproduces R18's deterministic saturation on all 13,599 atlas representatives, checks 13,390 non-overfull extensions, 12,906 disjoint tight representatives, 5,674 overlapping maximal pairs and uncrossing subtractions, 1,228 complement bounds (925 with a strictly stronger right side), 6,964 nontrivial quotient-family checks and explicit glues, 12,906 odd quotient slack identities, and 261 fixed-palette controls. In this small atlas no two nonsingleton blocks occur together; a new explicit 18-vertex degree-seven saturated control contains two 9-vertex tight parts, each with two deficient vertices, five crossing edges and total deficiency four; its quotient has two vertices with five parallel links. A separate 14-vertex degree-five K_{5,5} plus K_4 control has four singleton deficient blocks and D=8>5, testing the high-r case. The two-star reserve implementation is checked on all 18,012 profiles with 0..3 exterior vertices, arbitrary simple exterior, port and link multiplicities 0..2, at the sufficient budget. Failure of this particular sufficient budget one unit below is not a noncolorability certificate. The two noncolorable boundary graphs preserve internal obstruction under whole-support contraction. No new finite atlas coverage or Lean certification is claimed. R33's integrated stage passed using actual R32 host odd-set coverage rows. Earlier verification stages were not repeated locally; unchanged full gate and all prior certified Lean sources and certificates remain mandatory. Next consolidation: R33 is candidate 1/8.

## R34 — Parity-forest regular completion (fourth batch 2/8)

R33 host verification passed. Let G be simple, non-overfull at positive integer palette k, with even order n, maximum degree <=k, and D=sum_v(k-d(v))<=2k. Remove the even-k restriction from R21 as follows. Write a(v)=k-d(v), and T={v:a(v) odd}. For every connected component C, |T intersect C| has parity k|C|, since the degree sum of C is even. Every odd component has D(C)>=k by non-overfullness. Thus there are at most two odd components, and since n is even there are zero or two. If k is odd and there are two odd components, D=2k. Select one member r_i of T in each of those two components; otherwise select none. Let T' be T with these selected vertices removed. T' meets each component evenly.

A spanning-tree bottom-up parity construction produces a subforest F of G whose odd-degree vertices are exactly T': process leaves upwards, retaining the parent edge precisely when the remaining parity demand at a vertex is odd, and toggle the parent's demand; each component root ends with even demand. Give F a balanced orientation by adding a dummy vertex at each odd-degree vertex (equivalently, use a single auxiliary vertex with one edge to each such vertex), orient closed Euler trails, and remove the dummy edges. Its divergence b_0(v) is zero at even-degree vertices and +/-1 at odd-degree vertices. For the two selected roots only, add +1 and -1 respectively to obtain b. Then sum b=0, |b(v)|=a(v) mod 2. For any A, |sum_A b|<=cut_G(A)+1 if selected roots exist, and <=cut_G(A) otherwise: the subforest divergence is bounded by its crossing edge count, and opposite root signs contribute at most one. For even A, sum_A b has the same parity as cut_G(A), since sum_A a=k|A|-sum_A d. Thus the extra one is impossible, and |sum_A b|<=cut_G(A).

Add vertices X,Y with x(v)=(a(v)+b(v))/2 edges from v to X and y(v)=(a(v)-b(v))/2 edges from v to Y. Add p=k-D/2 edges XY. Nonnegativity, integrality, and sum x=sum y=D/2 establish k-regularity of the completion H. An odd set with neither new vertex has cut_H(A)=cut_G(A)+D(A)>=k. A set with both new vertices is handled by complement. An odd set A union {X} has even A and cut_H=k+cut_G(A)-sum_A b>=k; the Y case uses +sum_A b. Hence H has every odd cut >=k, with no colorability hypothesis. This proves existence of a loopless regular non-overfull multigraph on n+2 for all k, not just even k. Moreover H is simple exactly when max a(v)<=2 and p<=1, i.e. 2k-2<=D<=2k and no individual deficiency exceeds two. These conditions are also necessary for ANY simple k-regular induced completion using exactly two new vertices (the two possible ports at each old vertex and at most one XY edge). If H is simple and n+2<3k, the regular subclass of the conjecture implies the original instance. No claim that this particular H is colorable whenever G is. R18's saturated deficiency bound floor((k+1)^2/4)<=2k for 1<=k<=6 gives universal applicability of the multigraph completion for even-order saturated graphs at those palettes, but not simplicity. Graphs already regular require no added vertices.

**Independent verifier repair/strengthening.** R21's legacy `oddset_checks.counts` uses adjacency bitsets appropriate only to simple graphs and therefore undercounts induced parallel-edge occurrences in its direct completion output. The R34 gate independently regenerates every R21 direct one-/two-vertex atlas completion, fixed-palette case, targeted direct example, and Petersen boundary and verifies actual multiplicities using a weighted adjacency matrix subset recurrence. It leaves the historical stage/ledger intact and adds a mandatory exact replay. All 927,632 legacy atlas odd cuts, 1,664 fixed-palette odd cuts, and 640 example/boundary cuts pass, including 203,664 atlas rows in which the earlier internal-edge counts differ. The prior mathematical proof is unaffected by this verifier weakness; the earlier claim of independent multigraph cut verification was too strong until this replay. New outputs also have exact multiplicity checks; targeted controls compare the recurrence to direct edge-occurrence cut summation.

The R34 stage checks 13,599 atlas representatives (13,390 positive-palette non-overfull); 3,828 direct two-vertex completions, including 2,000 newly eligible odd palettes and 47 two-odd-component cases; 1,223 simple completions, 1,067 simple completions within n+2<3k; 1,918,632 actual odd cuts and 959,316 mixed cut identities. Of 3,828 completions, 3,827 admit verified proper k-colorings; one simple cubic completion on ten vertices is noncolorable although its eight-vertex original is colorable. The exact original coloring and completed edge list are stored in R34.json; the completion is outside the strict threshold. This demonstrates that completion is a one-way reduction rather than an equivalence. Additionally 12,368 saturated even-order atlas extensions have D<=2k (6,426 already regular; 23 simple two-vertex completions), with 6,272,296 further odd cuts. Fixed-palette controls cover 243 graph/palette pairs; four targeted controls include a connected odd-palette simple completion, two odd components with deficiencies one, two odd components with deficiency two, and noncolorable Petersen-minus-vertex plus isolate. The new stage is read-only and compares a separate fixed ledger; prior gates and all 111 audited Lean declarations unchanged. No new Lean certification or finite-order coverage is claimed.

## R35 — Missing-color pair orientation and exact two-port extensions (fourth batch 3/8)

R34 passed the remote Python-only gate. Let G be an even-order simple graph of maximum degree <=k, k>0, with deficiencies a(v)=k-d_G(v) and D=sum a(v)<=2k. For any integer vector 0<=x(v)<=a(v), sum x=D/2, form H_x by adding two vertices X,Y with x(v) parallel incidences vX and a(v)-x(v) incidences vY, and k-D/2 parallel XY edges. H_x is k-regular, and restriction gives Colorable(H_x,k) => Colorable(G,k). Put b(v)=2x(v)-a(v). If G is non-overfull, the R34 mixed-cut identity gives an exact graph-only equivalence: H_x is non-overfull iff |sum_A b|<=cut_G(A) for every even A. Sets with neither new vertex use the original density inequalities, and those containing both use complement. This equivalence applies to arbitrary splits, not just the parity-forest split.

**Fixed-color orientation theorem.** Starting from any proper k-coloring of G, use R21 alternating exchanges to balance class sizes. Because n is even, each color is missing at an even number of vertices, and balancing bounds the difference of missing counts by two. Their sum is D<=2k; therefore every count is zero or two. Construct loopless multigraph P on V(G), with one edge (labeled by its color) between the two distinct vertices missing each deficient color. Then d_P(v)=a(v), |E(P)|=D/2. A prescribed H_x extends this balanced coloring precisely when P admits an orientation with outdegree x(v) at each vertex: the tail receives the edge to X and head the edge to Y, with the pair color; the k-D/2 fully present colors go on XY. Conversely every extension uses each color either on XY or on one port of each new vertex, so its restriction is automatically a balanced coloring, and the corresponding orientation has those outdegrees. Parallel occurrences are distinguished by their color labels throughout.

For any prescribed outdegrees x, existence is equivalent to |sum_A b|<=cut_P(A) for ALL A (not merely even A). Necessity follows by summing divergences. For sufficiency begin with any orientation. As long as an outdegree exceeds its target at u, seek a directed path to a vertex with deficient outdegree. Reversing its arcs decreases the total positive surplus by one and preserves intermediate degrees. If no such path exists, the reachable vertex set A has no outgoing arc, every vertex there has outdegree >= target, and at least u has strict surplus. Hence sum_A x<e_P(A), contradicting the cut inequality because sum_A a=2e_P(A)+cut_P(A). This is a constructive proof with no external orientation theorem or flow solver assumed. Failure yields a specific violated cut. The algorithm handles parallel occurrences. An equitable orientation (Euler trails with auxiliary edges at odd-degree vertices) gives |b(v)|=a(v) mod 2. Consequently G is k-colorable iff SOME minimally imbalanced H_x is k-colorable. Under max a<=2 and D>=2k-2 this completion is simple. This is an existential equivalence, not an algorithm for coloring an unknown G or a claim about the arbitrary R34 graph-only completion.

**Universal split criteria.** Let O={v:a(v) odd}, o=|O| even. Minimal imbalance means b=0 outside O, and b=+/-1 on O with exactly o/2 plus signs. For any A, max over all these splits of |sum_A b| is min(|A intersect O|,|O\A|), attained by taking as many plus signs as possible inside A (or its complement). Thus every minimally imbalanced split preserves odd-cut density iff cut_G(A)>=this minimum for all EVEN A. Every such split extends a given balanced coloring iff cut_P(A)>=the minimum for ALL A. For even A, cut_P(A) is the number of colors crossing the G cut an odd number of times (since |A| is even), so cut_P(A)<=cut_G(A) and their parities coincide. For odd A it counts the colors crossing an even number of times, yielding cut_P(A)>=k-cut_G(A). For all A cut_P(A) has parity |A intersect O|. If o<=2 then the universal fixed-color inequality holds automatically by parity: the only positive minimum is one with odd cut parity. Therefore for o<=2 EVERY minimally imbalanced split is colorability-equivalent to G (if G is uncolorable restriction already proves the reverse). For o=4, the sole possible violation has |sum_A b|=2 and cut_P(A)=0, so a given minimally imbalanced split extends the fixed balanced coloring iff its divergence sums to zero in each connected component of P. Necessity holds for any o; sufficiency here follows because the only possible obstruction is a union of components. For o>=6 that simpler component criterion is not asserted.

**Exact verification.** Atlas representatives through order eight: 3,828 even-order positive-palette non-overfull graphs with D<=2k, exactly matching the R34 stage, of which 1,540 have at most two odd deficiencies. Balancing required 4,711 alternating exchanges; 15,925 missing-pair edge occurrences, 959,316 pair cut identities. Enumerate all 23,209 minimally imbalanced splits; 23,175 cut-valid, 34 invalid, 17,113 extend the first balanced coloring, 6,096 have explicit failed-orientation cut witnesses; 6,058 further cut-valid splits are colored by an independent exact edge-coloring search and four are noncolorable simple cubic completions on ten vertices, outside n+2<3k. The latter are independently checked by enumerating all 24 perfect matchings and testing whether their residual 2-regular edge-occurrence graph is bipartite. The noncolorable completions are recorded, not treated as conjecture counterexamples. All 3,828 originals have at least one explicit minimally imbalanced completion; 3,814 satisfy the universal graph-cut condition and 2,349 the universal fixed-color condition for the selected balanced coloring. 10,902 four-odd-vertex profiles check the component criterion. 36,283 path reversals and 3,089,152 actual multigraph odd cuts (the cut-valid fixed-color failures) are checked. The atlas tests do not cover all arbitrary imbalances; a separate 243 graph/palette control collection at order four tests all 869 integer port splits in the 110 applicable cases, independently checks 27,808 actual odd cuts, and verifies 779 colorable completions. The universal fixed-color criterion is not evaluated against all arbitrary splits, only the minimal imbalance theorem.

The orientation algorithm is separately compared with exhaustive orientation enumeration over every four-vertex multiplicity profile 0..2 per pair with total edges <=7: 561 profiles, 31,121 orientations, 16,285 target vectors (13,759 feasible, 2,526 infeasible). The R34 cubic exception is repaired by moving old vertex 1's port to X and vertex 2's port to Y, with exact new coloring and all odd cuts verified. Petersen-minus-vertex plus an isolate remains a genuine noncolorable boundary: all six minimally imbalanced splits are cut-valid and noncolorable, independently checked by 60 perfect matchings. The new stage preserves the R34 multiplicity-aware replay and all prior checks. No additional all-degree graph-order coverage or new Lean certification; the general completion selection still requires a coloring, and the regular subclass itself remains an open obligation of the general proof. The newly derived criteria and constructive proofs are intended for the next consolidation; only the R32 111 audited declarations are certified.

## R36 — Pair compression and tight-exterior gluing (fourth batch 4/8)

R35 passed uninterrupted remote verification. This revision returns to decreasing order, rather than regular completion by adding vertices. Work at a fixed positive palette k, with a simple non-overfull graph G, d(v)<=k, a(v)=k-d(v), D=sum a(v), f(A)=k|A|-2e(A)=D(A)+cut(A). All graph-only criteria below precede any coloring search.

**Pair identification and lifting.** For distinct u,v let eps=1 if uv is an edge, 0 otherwise, and L=d(u)+d(v)-eps (the number of original edges incident to either). If L<=k, identify u,v into a single vertex z and delete uv if present, retaining other edge occurrences, including any parallel pairs. The degree at z is L-eps, and all other degrees are unchanged. The quotient Q is simple precisely when u,v have no common neighbor. Any proper k-coloring of Q gives a proper coloring on G-uv by transferring occurrence colors; when uv exists, at most L-1<=k-1 colors are used by the union of remaining incident edges, so a free color extends to uv. This is a one-way implication, not a claim that all original colorings identify. A non-overfull simple Q of order n-1 is sufficient to exclude a minimum-order counterexample within n<3k, using the smaller-order conjecture if delta(Q)=k and Vizing if delta(Q)<k. For a nonsimple Q this induction is not licensed.

For odd quotient subsets not containing z, density is unchanged. Those containing z correspond bijectively to even original subsets A containing both u,v, with e_Q(A')=e_G(A)-eps and |A'|=|A|-1. Thus the exact non-overfull criterion is f(A)>=2k-2eps for every even A containing the pair. In particular, by f(A)-f(V\\A)=2D(A)-D and the non-overfull odd-set bound f(B)>=k when |B| is odd, it is sufficient that 2(a(u)+a(v))-D+k(n mod 2)>=2k-2eps. This latter condition uses only global deficiencies.

**Size-dependent improvement.** Put h=a(u)+a(v), s=|A| even, b=n-s. The complement bound is f(V\\A)>=max(0,k(b mod 2),b(k-b+1)), using non-overfullness and simplicity. Therefore f(A)>=2h-D+max(0,k(b mod 2),b(k-b+1))=:F_s. Direct degree counting also gives 2e(A)<=ks-h. The edges not internal to the pair are bounded by choose(s-2,2)+min(L-eps,2(s-2)), and when Q is simple by choose(s-1,2). Define U_s as the minimum of those applicable bounds, floor((ks-h)/2)-eps and floor((ks-F_s)/2)-eps. If U_s<=k(s-2)/2 for every even 2<=s<=n then Q is non-overfull. This entails only O(n) scalar checks after degrees and common-neighbor status are computed, subsumes the coarse global condition, and does not assume a coloring or optimize over subsets. Its failure is inconclusive; the exact even-subset test can still succeed.

**Tight exterior extension.** If n is odd, set t=(D-k)/2>=0. For every pair, non-overfullness of the odd exterior F=G-{u,v} gives L>=k-t; equality iff e(F)=k(|F|-1)/2. In that equality case any proper k-coloring of F has each color missing at exactly one exterior vertex. At each exterior vertex assign distinct missing colors to all edges into {u,v} (there are at most its deficiency inside F). These port colors are globally distinct, by uniqueness of the missing vertex per color. If uv exists, the number of ports is L-1<=k-1, so choose an unused color for uv. This proves colorability equivalence of G and F even when the identification has parallel edges. It also shows Q is colorable whenever F is. Under smaller-order induction and Vizing, a minimum-order counterexample of odd order must satisfy L>=k-t+1 for all pairs, since F is simple and smaller, and if its maximum degree is below k then Vizing suffices. This is a direct proof of the two-exterior-vertex case of the earlier tight-contraction reduction.

If n is odd and G has at most two deficient vertices, D>=k. One deficient vertex must have deficiency k and be isolated (remove it). With exactly two deficient vertices u,v, the exterior consists of full-degree vertices; its odd cut satisfies cut(F)=2k-D-2eps>=k. Hence D=k, eps=0, L=k and F is tight. These graphs cannot be minimum-order counterexamples, even with common neighbors of u and v. This is conditional on the smaller-order conjecture and Vizing, not an unconditional proof of the regular subclass.

**Independent even critical deficiency restriction.** Let C be a deletion-critical graph on its even nonisolated support at palette k. R09's endpoint missing-color parity yields D>=2(a(u)+a(v)+1) on every edge. Each deficient vertex has a neighbor, so a(v)<=D/2-1. A regular even critical support is already excluded by that endpoint inequality. A positive deficiency vector cannot have fewer than three entries, and D is even, hence D>=4. If there are exactly three deficient vertices then D>=6 and they are independent: a deficient edge requires a(u)+a(v)<=D/2-1, forcing the third deficiency >=D/2+1, impossible. For exactly four deficient vertices, two disjoint deficient edges would similarly imply D<=D-2; the induced deficient graph has matching number at most one, so its nonisolated part is a star or triangle. This deduction applies to critical graphs, not automatically to the edge-maximal saturation supergraph; they must not be conflated. The checker tests necessary scalar profiles, not exhaustive realizability as critical graphs.

**Exact verification.** On the 13,599 atlas representatives, the stage checks all 365,336 vertex pairs in the 13,390 positive-palette non-overfull graphs. There are 115,407 admissible pairs (36,230 adjacent, 67,248 with parallel quotient edges), 7,092,305 quotient odd-set identities, 3,546,153 complement rows, and 452,831 size inequalities. Of the admissible pairs 113,936 yield non-overfull quotients and 1,471 fail; all 113,936 valid quotients are explicitly colored and lifted, including 47,491 simple quotients. The coarse global criterion certifies 249, the size criterion 18,517 (18,268 more), while neither criterion asserts necessity. 222 tight exteriors are explicitly glued, 15 with parallel identification. The stage separately saturates each of the 13,390 original non-overfull graphs using R33's deterministic extension, checks 1,408 admissible pairs, 51,109 odd quotient rows, and 1,181 explicit lifts (227 density failures); 1,134 tight exteriors glued, 178 parallel. All 26 original and 389 saturated odd low-deficiency cases are colorable in this atlas. Counts are per original representative/pair, not distinct quotient isomorphism classes.

Three targeted controls include two connected nine-vertex degree-six graphs formed from a tight seven-vertex exterior with six ports on two new vertices; one identification is simple, the other has a parallel pair. A separate adjacent-pair tight exterior tests adding the removed edge. All controls explicitly glue. Petersen-minus-vertex has no admissible pair and no tight exterior of this form. Independent abstract positive deficiency vectors of length 1..6, entries 1..5, comprise 19,530 profiles (9,765 even total, 9,636 satisfying the necessary single-vertex constraints, including 23 length-three and 269 length-four profiles); 372 disjoint-edge pair checks in the length-four profiles. No new exhaustive graph-order coverage. The new read-only stage compares the fixed ledger and R11/R33 coverage, and passed locally against the R35 host log. All earlier certificates and the ordinary full Lean gate remain unchanged; new mathematical deductions await the next consolidation.

## R37 — Near-tight odd exterior extension and odd critical parity (fourth batch 5/8)

R36 passed the host Python-only gate. Let G be a simple non-overfull graph of odd order n at positive palette k, with total deficiency D and slack t=(D-k)/2. For two vertices u,v, let F=G-{u,v}, s=k(|F|-1)/2-e(F), eps=1 if uv is an edge, P the number of edges from F to the pair, and L=P+eps=k-t+s. R36 required s=0 for its unconditional fixed-exterior coloring extension, and L<=k for identification. The following approach allows larger s and L>k.

**Exact extension of a fixed exterior coloring.** In any proper k-coloring of F, each color misses an odd positive number m_c of vertices, and sum_c (m_c-1)/2=s. Call a color unique if it misses exactly one vertex, repeated otherwise. Let U(w) count unique colors missing at exterior vertex w and p(w) count its ports to u,v. For each repeated color c choose a matching M_c of size 0,1 or 2 among port edges whose exterior endpoint misses c. Require distinct chosen edges across colors, and at each w at least max(0,p(w)-U(w)) chosen incident edges. These conditions are necessary and sufficient to assign colors to all ports: all remaining ports can independently receive distinct unique missing colors at their own exterior vertex, since those colors occur nowhere else in missing lists. If uv is an edge, one additional condition is necessary and sufficient: P-sum_c max(0,|M_c|-1)<=k-1. Indeed the left hand side is exactly the number of distinct colors used on ports, and uv needs a color unused by both centers. The independent edge-by-edge list search checks this characterization without using repeated-color decomposition. No existing coloring of G is supplied to the extension test.

For a repeated color missing m=2q+1 vertices, at most 2m single-port choices and m(m-1) two-port choices are possible (opposite centers, distinct exterior endpoints). Including empty, this is at most m^2+m+1=4q^2+6q+3<=13^q for q>=1 (base equality; induction since 13(4q^2+6q+3) >= 4(q+1)^2+6(q+1)+3). Multiplying over repeated colors gives at most 13^s combinations, followed by polynomial local verification/assignment. Thus the fixed-color extension problem is fixed-parameter tractable in the exterior slack s, even without balancing. R21 balancing ensures that when 0<=s<=k exactly s colors miss three vertices and the rest miss one. For s=2 an unbalanced coloring can instead have one color missing five vertices. The checker first balances, then attempts single alternating-component swaps that keep balance and, if necessary, swaps that do not keep balance. These are bounded repair searches, not a complete search of exterior colorings.

**One-slack graph-only sufficient certificates.** For s=1 every proper coloring of F has exactly one triple-missing color, at a set B of three distinct exterior vertices of degree <=k-1 in F; all other colors are unique. Given B, U(w)=k-d_F(w)-1_{w in B}. Thus extension feasibility depends only on B and the graph, not the names or assignments of any other colors. In this case a repeated-color matching must cover all w in B with p(w)>0 and d_G(w)=k; if uv is present and P=k, it must additionally have size two. When uv is absent or L<=k, and at least three exterior vertices have degree below k in F, the raw universal test over all hypothetical triples is equivalent to the entire set of saturated exterior port neighbors admitting a matching into the two centers: if it has three vertices, choose those as B; if two cannot be matched to distinct centers, choose a B containing them. Conversely a matching covering the entire set can be restricted to any B. The raw test is only a sufficient graph-coloring condition (it may reject triples that are unrealizable). An actual triple B must admit a perfect matching on F-B, and removing that matching must leave a (k-1)-degree-capped non-overfull residual, by the other k-1 colors. Because B consists of deficient vertices in F, the residual degree bound is automatic. For any bad hypothetical B, reject its realizability if no such matching exists; this gives two nested stronger graph-only criteria using existence of a perfect matching, then existence of one satisfying the odd-set inequalities. The checker explicitly enumerates these matchings, with early success only for a verified non-overfull residual. No full graph coloring search is used by these certificates. If the strongest certificate passes and F has a proper k-coloring, G does as well. In a minimum-order counterexample in n<3k, smaller-order induction or Vizing gives a coloring of F, hence no such pair can pass. This is conditional on those induction premises, not universal existence of a pair.

**Independent critical missing-color restriction.** Let C be deletion-critical at palette k on an odd nonisolated support, non-overfull. Write a(v)=k-d(v), D=sum a(v)=k+2t. For any edge xy, a coloring of C-xy exists; x,y have disjoint missing color sets (otherwise extend xy). The missing incidence total is D+2=k+2(t+1), each color missing at an odd positive number of vertices. Every vertex missing a color is either deficient in C or one of x,y. There must be at least one color missing at >=3 vertices. With at most two deficient vertices, select an edge incident to a deficient vertex (there is one since D>=k>0 and support nonisolated). At most three vertices can miss any color, and if there are three they include both endpoints, which cannot share a missing color. Contradiction. If exactly three deficient vertices, an edge joining two would restrict all missing colors to the three deficient vertices, again forcing the endpoints to share a triple-missing color. Thus the three deficient vertices are independent. For any edge xy with x deficient and y saturated, all missing colors occur among x,y and the other two deficient vertices z,w. Each color misses either one or three vertices because x,y cannot both miss it. Exactly t+1 colors miss three, and those are precisely the intersection of the missing sets at z,w, each also missing at exactly one of x,y. Thus a(z),a(w)>=t+1. Choose a neighbor of each deficient vertex in turn, obtaining min a(v)>=t+1, so k+2t>=3(t+1), i.e. t<=k-3. More explicitly the abstract incidence feasibility for an edge from x to a major vertex is equivalent to t+1<=min(a(x)+2,a(z),a(w)): allocate the t+1 triple colors between x and y according to their respective row capacities a(x)+1 and 1, and use singleton colors to fill the remaining row capacities. This is an incidence characterization, not sufficiency for critical graph realizability. The theorem uses the elementary deletion-critical and parity deductions only, not smaller-order induction or Vizing adjacency lemma.

**Exact verification.** Across the odd orders of the 13,599 atlas representatives there are 1,022 positive-palette non-overfull graphs (1,001 eligible), 21,129 pairs. The original 222 tight, 937 one-slack and 2,711 two-slack pairs all have colorable exteriors, and the 3,870 fixed-color decisions agree with independent list search. 3,294 initial balanced colorings extend, 484 additional balanced single-component repairs and 3 unbalanced repairs give 3,781 explicit lifts, including 1,630 with L>k; 89 attempted pairs remain unresolved by the bounded repair, not evidence of noncolorability. The 1,022 saturated extensions similarly give 1,134 tight, 2,872 one-slack, 5,160 two-slack, 9,166 exact decisions, 5,394 initial successes and 3,024 balanced repairs, 8,418 lifts (7,284 beyond L<=k), 748 unresolved. All original and saturated tight counts cross-check R36. Raw one-slack universal certificates improve from 518 to 544 to 567 original pairs, and 398 to 488 to 656 saturated pairs. In total 24,836 hypothetical triples, 12,846 bad supports, 3,833 absent perfect matchings and 4,024 absent density-preserving matchings (latter includes former), 144,208 residual odd rows, 2,436 simple structural equivalences; independent unbalanced queries number 699 for original and saturated graphs. Three larger odd cyclic-factor examples at (n,k)=(9,4),(11,4),(13,5) and two R36 near-tight perturbations supply 32 explicit extensions, including 30 beyond L<=k. Three R29 critical negative controls pass 42 deletion checks and 18 triple-intersection checks; none of their 99 near-tight pairs extends and none passes the graph-only guarantee. Independent abstract controls check 732 list assignments (648 feasible, 84 infeasible), and 952 deficiency vectors for k=2..8, with 1,148 deficient-edge incidence queries and 1,198 major-edge queries, 126 profiles with all major edges incidence-feasible (70 positive slack). No new full graph-order coverage, no Lean promotion. New stage integrated against R36 host coverage, preserving earlier cumulative checks and the full verification gate.

## R38 — Exposed-vertex conditioned matching safety (fourth batch 6/8)

R37 passed the cumulative Python-only host gate. Let G be simple, positive palette k, degree <= k, odd order n, non-overfull, and tight on its whole vertex set: e(G)=k(n-1)/2. Write a(v)=k-d(v), so sum a(v)=k. By the external Edmonds matching polytope theorem, x_e=1/k is a convex combination of matchings. Every positive-weight matching is near-perfect, saturates every degree-k vertex, and attains every tight odd-set equality, since these linear inequalities are tight at x. Let F denote the matching face satisfying these equalities. For every deficient vertex v, the total fractional mass of matchings exposing v is exactly q_v=a(v)/k, because the incident edge marginals sum to d(v)/k. Thus the branch F_v is nonempty independently of colorability. Every proper k-coloring also partitions the edges into near-perfect matchings, with exactly a(v) classes exposing v. Consequently G is k-colorable iff, for any chosen deficient vertex v, some M in F_v leaves a (k-1)-colorable residual. For every such matching the residual remains tight on all n vertices, and its new deficiency vector is a'(w)=a(w)-1_{w=v}. Safe (non-overfull residual) is necessary but not alone sufficient for this coloring equivalence.

For an odd set S write h=(|S|-1)/2, t=kh-e(S), X=h-|M intersect E(S)|, u=1_{v in S}, c=|M intersect cut(S)|. Counting matched endpoints in S gives 2X=c+u-1. Put A=S-{v}, B=(V-S)-{v}. Let nu denote maximum matching cardinality, including the empty matching. Let C be the bipartite cut graph between A and B. Independent row bounds are

  L_vs=max(0,h-nu(G[A]),floor((|B|-2nu(G[B])+u-1)/2)),
  U_vs=floor((nu(C)+u-1)/2).

The lower bounds follow from internal matching capacity in A and c=|B|-2|M intersect E(B)|; the upper follows because crossing matching edges form a matching of C. All actual branch values lie in [L,U]. For the cut capacity, the crude cardinal alternative is min(|A|,|B|). Tight constraints already hold in F; use the R27 retained positive-slack constraints, which detect any unsafe face matching. If all U_vs<=t, every matching in that branch is safe. The capacity checks use independent enumeration of matchings against an augmenting-path bipartite algorithm and memoized induced-subgraph maximum matching recurrence. No coloring or face enumeration is needed to compute these bounds (the checker does independently enumerate the face to verify them).

**Stratified penalty certificate.** Use integer scaled penalty p(M)=sum_s w_s X_s(M), with common denominator d=lcm_s(t_s+1), w_s=d/(t_s+1), and mean numerator m=sum_s w_s t_s (so E p=m/k). Any unsafe face matching has p>=d. For each v let l_v be any lower bound on p in F_v and b_v any lower bound on p for unsafe matchings in F_v (or certify no unsafe matching). Then m>=sum a(v)l_v. If

  m < sum_w a(w)l_w + a(v)(b_v-l_v),

not all matchings of positive fractional weight in branch v can be unsafe; hence some safe matching exposes v. A branch certified to have no unsafe matching is automatically safe by its positive mass. For a global certificate, m<sum_v a(v)b_v excludes every branch being unsafe, with the no-unsafe case again immediate. The simple earlier bound m<a(v)d follows by l_v=0,b_v=d. Graph-only bounds are l_v=sum w_s L_vs and b_v=max(d,l_v+min_{s:U_vs>t_s} w_s max(0,t_s+1-L_vs)); if the candidate set is empty the branch is universally safe. Exact conditional face minima give stronger bounds, independently enumerated here for comparison, not a claimed efficient general procedure.

**Rowwise conditional safety.** For each retained row define R_s=sum_w a(w)L_ws. The exact unconditional marginal E X_s=t_s/k gives R_s<=t_s. In branch v the conditional expected nonnegative excess X_s-L_vs is at most (t_s-R_s)/a(v). Skip rows U_vs<=t_s. If any L_vs>t_s, branch is necessarily unsafe and this certificate cannot pass. Otherwise violation of row s implies X_s-L_vs>=t_s+1-L_vs>0, so Markov's inequality bounds its conditional probability by min(1,(t_s-R_s)/(a(v)(t_s+1-L_vs))). The union bound yields a safe matching in this specific branch whenever the sum of these rational bounds is strictly below one. This uses individual row marginals, not an assumed independent distribution of row violations, and requires no joint matching-face enumeration for its sufficient test. It is not a universal theorem that these inequalities hold. Edmonds remains an external premise for all the fractional-marginal conclusions.

**Verification.** Among 13,599 original representatives, 1,022 positive-palette odd non-overfull graphs (1,001 eligible), 87 are tight (81 eligible); all 1,022 greedy saturated odd graphs are tight. These yield 259+2,966=3,225 exposed branches, 1,188+18,309=19,497 face matchings, all safe and 3,225 explicit coloring lifts. These atlas cases have no retained positive-slack R27 rows, so the new nontrivial capacity and probability inequalities are exercised on larger controls. Three cyclic-factor controls and 60 deterministically sampled unions of disjoint near-perfect factors at n=9,11 and k=4 give 63 positive controls, all within n<3k. Their input colorings are checked but not supplied to the matching or row computations. There are 222 exposed branches, 2,136 face matchings, 14 unsafe and 2,122 safe. Cardinal universal guarantees 128, cut guarantees 205, exact all-safe branches 209. Coarse branch mean guarantees 156, graph-only stratified 216, exact stratified 220, rowwise 222 (six beyond graph-only stratified). All 222 receive explicit coloring lifts; two first safe selections leave noncolorable subcubic residuals, independently confirmed via degree-three matching enumeration and bipartite residual tests, then repaired by a different safe matching exposing the same vertex. These witnesses are recorded. All three R29 critical boundaries have nine total exposed branches and 18 face matchings, all unsafe and none certified. Across all groups 3,881,064 direct residual odd-set checks; 314 cut capacity checks and twice as many independent induced-shore capacity checks, 3,132 matching-row identities on larger controls/boundaries. No new exhaustive graph-order coverage. The integrated R38 stage passed locally with actual R37 host R11 coverage rows; earlier cumulative stages passed on the host and are unchanged. No new Lean certification; 111 audited declarations remain the baseline.

## R39 — Paired matching stripping and exposure-multiset induction (fourth batch 7/8)

R38 passed the cumulative remote Python-only gate. Work with a simple odd-order non-overfull graph G at positive palette k>=2, tight on its whole vertex set, degree <=k. Let h=(n-1)/2, a(w)=k-d_G(w); sum a=k. For prescribed u,v (possibly equal), let b(w)=1_{w=u}+1_{w=v}, require b<=a. A proper k-coloring decomposes into k near-perfect matchings and exactly a(w) of its classes expose w. Thus for *every* admissible exposure multiset {u,v}, G is k-colorable iff there is an edge-disjoint pair of near-perfect matchings with those exposures whose residual is (k-2)-colorable. The forward implication chooses two classes using their exposure counts; the reverse assigns two fresh colors. There is no assumption of colorability in searching for these pairs.

**Union characterization and exact count.** For F=M1 union M2, d_F(w)=2-b(w), |F|=n-1. F has maximum degree two and is bipartite. When u!=v, the only two vertices of degree one must be endpoints of one path; its length is even, since the remaining components are even cycles and n is odd. When u=v, the only isolated vertex is u and all other components are even cycles. Conversely any subgraph with these degrees and bipartite components splits by alternating along the even path and cycles into two near-perfect matchings exposing the prescribed vertices. If c is the number of cycles and p=1_{u!=v}, the number of unordered pairs of matching edge sets with that union is 2^(c+p-1), since each component has two alternating assignments, modulo the global exchange of colors. Here k>=2 and tightness with positive degree guarantees n>=3. For a fixed ordered pair of distinct exposures, the path orientation is forced and each cycle remains independently flippable. The Python stage independently splits each union and verifies the multiplicity identity. On order<=5 it independently enumerates edge subsets of size n-1 satisfying the degrees, bipartiteness and tight equalities, rather than merely trusting the matching enumeration.

**Two-step density and degree.** Let S be odd, h_s=(|S|-1)/2, t_s=k h_s-e_G(S), X_i=h_s-|M_i intersect E(S)|. The residual G-F has deficiency relative to k-2 equal to a-b and slack t_s-X_1-X_2. Thus it is non-overfull at k-2 exactly when X_1+X_2<=t_s for every odd S. Each X_i>=0, so joint safety implies each separate removal is safe. Conversely, separate safety only bounds the two deficits individually and does not imply their sum bound. If k<=4, a jointly safe union always produces a colorable residual: at k-2=0 there are no edges, at 1 the edges form a matching, at 2 every component is a path or cycle, and an odd cycle would violate its odd-set density. This gives an exact structural coloring equivalence for every admissible exposure pair in tight odd graphs of palette 2,3,4. For k>=5, the safe residual still needs a coloring or applicable induction theorem; its order may exceed 3(k-2). Each tight original odd set is saturated by both factors of any safe pair, so restriction to the R25 full tight matching face loses no safe pairs. Rows with t_s>=2h_s are automatic. Degree-inadmissible pairs exposing a vertex twice with deficiency one are rejected before density tests.

**Graph-only cut bound.** For c_S=|F intersect cut_G(S)| and B=b(S), endpoint counting gives 2(X_1+X_2)=c_S+B-2, hence c_S congruent to B modulo 2. The cardinal bound C0=min(2|S|-B,2(n-|S|)-(2-B)). Refine it by taking the minimum with |cut_G(S)| and both shore sums of min(d_cut(w),2-b(w)). Round either bound down to the parity of B, obtaining C. Then X_1+X_2 <= (C+B-2)/2. If this upper bound is <=t_s for all retained positive-slack rows, every admissible disjoint pair in that branch is jointly safe. This alone is not an existence theorem. However, if a safe first matching exposing u exists, and a(v)-1_{u=v}>0, the residual is tight non-overfull with palette k-1. Applying the external Edmonds matching-polytope theorem to its uniform fractional edge vector gives a near-perfect matching exposing v with positive mass (R38), attaining all residual tight equalities. This second matching is disjoint from the first and lies on the original tight face: original tight sets have zero slack after the first removal, so the residual face enforces them too. Thus an admissible disjoint pair exists; it is jointly safe if the new universal cut bound holds. Without that bound or another safety argument, the second matching need not be safe in the residual. For k<=4 the combination of a first safe existence certificate and the two-factor cut bound proves k-colorability without relying on the lower-degree conjecture. This uses Edmonds as an explicit external theorem, not a new Lean axiom.

**Verification.** All original representatives and the same saturated odd graphs as R38 are examined. The nine tight palette-one inputs are retained in coverage but excluded from two-class stripping. The remaining 84 original and 1,016 saturated tight graphs give 369+4,425=4,794 admissible exposure pairs, all with explicit lifts. All 63 R38 larger controls (same exact edge lists) give 320 more exposure pairs and verified lifts, 310 constructively at palette <=4. Across the original, saturated and larger positive groups: 153,946 admissible unordered pairs, 137,379 distinct unions, 133,949 safe unions, 3,430 unsafe unions; 149,796 safe pairs, 4,150 unsafe pairs, including 4,076 individually safe but jointly unsafe pairs. Each such obstruction is genuine; first witness per graph is recorded for the larger controls, including the actual violating odd set encoded as a bit mask. There are 47,642,424 direct residual odd rows, 176,352 independent cut-bound comparisons with actual branch maxima, and 35 independent small-order union enumerations. 63,063 prescribed second-exposure existence queries after safe first matchings all pass; 63,046 have a jointly safe second selection, and 17 do not. Two first safe selections have no jointly safe continuation for any second exposure and are repaired by alternate unions; both are the degree-four controls (matching witnesses recorded). Universal branch certificates increase from 2,948 by cardinal bounds to 3,729 by cut-degree bounds, among 5,114 positive branches, compared with 3,867 universally safe branches by full enumeration. All nine exposure-pair branches of the three known critical boundaries have no admissible edge-disjoint pair on the tight face. No new exhaustive graph-order coverage or Lean promotion. The integrated stage passed against actual R38 host R11 coverage rows; earlier cumulative stages passed remotely and remain unchanged. R40 is reserved for full Lean consolidation.

## R40 — Fourth batch formal consolidation (8/8)

R39 host build exit=0, Python-only candidate 7/8. R40 adds 39 Lean theorem candidates to the existing 111-name audit baseline. The main graph-level deductions use actual `Graph`, `inside`, `EdgeMatching`, `removeEdges`, `Colorable`, and `HasOverfull`, not merely integer counts: removal of two edge sets equals union removal at the edge level; disjointness preserves second-matching inside counts; every induced-set residual density bound is equivalent to the sum of two matching deficits being at most original slack; a residual coloring lifts with two fresh colors; joint safety implies individual safety; single and paired degree loss identities. The conditional density result checks **all** vertex sets, including even sets, without an assumed odd-only bridge. Exposure ensemble existence is deduced from an explicit common-denominator marginal and positive deficiency; the finite weighted conditional safety theorem uses a strict mean of summed row penalties and an explicit bad-row threshold. The remaining arithmetic lemmas formalize tight subtraction, block packing, complement incidence, reserve palette budget, parity split and mixed cuts, simple mutual-edge budget, orientation cut necessity, four-odd cut capacity, balanced sign capacity, pair-compression rows, exterior slack/tightness, critical endpoint parity constraints, missing-color budget, exposed and paired matching cut identities, conditional row excess bounds, and paired deficiency/slack arithmetic.

Scope: the arithmetic hypotheses are explicit; R33 disjoint-representative existence and simultaneous contraction/gluing, R34 forest construction, R35 orientation sufficiency, R36 full compression/lifting construction, R37 fixed-color extension algorithm and missing-color critical deductions at graph level, R38 Edmonds decomposition and conditional row marginal derivation, and R39 alternating-component characterization and low-palette residual theorem are not all formalized end-to-end by this module. No external theorem is asserted by axiom, and no graph order coverage is promoted. The new Python checker independently enumerates all labeled graphs through order five at fixed palette max(2,Delta), retaining 1,022 non-overfull inputs, 36,594 disjoint matching pairs (not restricted to near-perfect pairs), 182,290 vertex degree rows, 1,160,423 all-subset density rows, and 6,551 explicit low-palette coloring lifts. The original R33–R39 checks remain mandatory and their ledgers unchanged. R40 exact controls passed twice locally; full Lean gate cannot run locally without Lake. The 150 named audit targets must pass on the configured worker before any promotion. The full conjecture remains open.

## R41 — Complete degree-four residual-core supergraph cover (fifth batch 1/8)

R40's remote run built BatchFour and the root successfully (1,995 jobs), all 150 theorem axiom audits passed with no new axioms, and the cumulative Python/full configured gate exited zero. This supersedes the pending R40 status. Start a new eight-candidate hybrid batch; do not change certified Lean files until the next consolidation.

**General monotone cover lemma.** Fix a simple base graph C on a specified vertex set of size n, a palette k and allowable edges A disjoint from C. Consider every G=C union F, F subset A, with maximum degree <=k. Each such G is contained in a degree-maximal extension Q, by repeatedly adding permissible edges with both endpoints deficient. If Q admits a proper k-coloring, every subgraph is k-colorable by restriction. If Q contains an overfull set S with excess q=e_Q(S)-k floor(|S|/2)>0, every non-overfull subgraph G containing C must omit at least q edges from (Q minus C)[S]. Consequently it is contained in some child Q minus J, where J is a q-element subset of these optional internal edges. Enumerating every such child covers every non-overfull subgraph retaining C. This terminates because q>=1. If C itself is non-overfull, enough optional internal edges exist for every branch. An overfull node is never itself claimed colorable. Degree-maximal roots and all child branches can be replaced by orbits under automorphisms of the fixed base and allowable edges; an explicit vertex permutation transports both proper colorings and density certificates. This is a general finite certificate architecture, not a claim that arbitrary terminal instances are colorable.

**Degree-four closure.** The R29 subcubic catalog consists of one order-nine and two order-eleven non-overfull critical cores. For each embedded core C (padded with isolated vertices to n=9,10,11 as applicable), use all missing simple edges as A, k=4. Vertex capacities are 4-d_C(v). The forward generator processes one vertex at a time and enumerates all choices of its later neighbors within remaining capacities. It prunes only if two finalized deficient vertices would have a missing edge, which precludes degree-maximality. Every returned root is independently checked maximal. For odd S let t=4 floor(|S|/2)-e_C(S); a row is active only if min(number of optional internal edges, floor(sum of optional vertex capacities on S /2))>t. This upper bound proves discarded rows cannot violate density; even S cannot violate by degree accounting. On an overfull state, select an active violating row with fewest q-element deletion choices and recursively cover all children. Check actual excess independently from the edge list. On a non-overfull state require an explicitly verified four-coloring and verify restriction to C. All orbit maps are actual permutations preserving C; because core low vertices and their disjoint major pairs determine the maps, enumerate pair permutations, pair flips, remaining major permutations, and unused vertex permutations, checking preservation and edge-index bijections. Memoized orbit states avoid redundant coloring searches. The first 32 positive orbit representatives per family are additionally checked by independent matching plus subcubic bipartite-residual search and direct odd-set counting.

**Independent coverage.** A separate unpruned reverse-vertex traversal of every degree-bounded extension verifies exact totals against forward and reverse memoized counting, and compares the entire degree-maximal mask set against the pruned forward generator. For every non-overfull mask, a missing edge can be added exactly when both endpoints are deficient and the edge is not internal to any currently tight odd row. Active rows suffice here because a discarded row cannot violate after any degree-permitted addition. Thus the reverse traversal independently obtains the full set of non-overfull maximal extensions. Every one is required to belong to the union of positive coloring orbits. Restriction then covers all non-overfull extensions, independently of the overfull deletion branch argument. Totals over the five fixed embedding families: 2,217,349 degree-bounded labeled extension instances, 1,955,596 non-overfull and 261,753 overfull; 96,177 degree-maximal roots and 563,040 non-overfull maxima; 56,404 processed orbit representatives including 47,168 explicit four-colorings and 9,236 overfull states, 107,957 exact deletion branches, 695,916 actual masks in processed orbits, 938,496 coloring edge checks, 160 independent matching-based coloring searches with 27,265 first-matching checks. Family overlap is permitted; these are not counts of distinct graphs across families or full order-eleven coverage.

**Bridge to the conjecture.** Let G be a simple non-overfull graph at palette 4, n<12, degree <=4. If G contains any of the catalog cores as a subgraph, R41 certifies G is 4-colorable (finite computational coverage, not yet Lean). Otherwise suppose there is a safe matching M, meaning it saturates the degree-four vertices and G-M is non-overfull at palette 3. If the residual is not 3-colorable, take a deletion-critical subgraph. By Vizing's theorem and the R09/R29 critical profile analysis (including external Vizing adjacency lemma), its support is one of the three catalog cores, hence G contains a core, contradiction. Therefore G-M is 3-colorable and assigning M a fourth color finishes. Conversely every 4-colorable G has a safe matching from one of its color classes (including empty classes if degree<4). Thus on this restricted order range, conditional on the R29 classification, 4-colorability is equivalent to existence of a safe matching; no separate residual-core avoidance hypothesis is needed. A hypothetical degree-four counterexample is core-free and has no safe matching. The existence of a safe matching for every eligible graph is still unproved, so this is not a complete degree-four or order-eleven proof. The result is not Lean-certified; general matching existence, all other palettes, and the full Overfull Conjecture remain open in this project.

## R42 — Low-cut residual witnesses and local matching endpoint budgets (fifth batch 2/8)

R41 passed the remote Python gate, with all five fixed-core coverage families and zero exit code. R42 addresses the remaining safe matching question by structurally identifying every minimal residual overfull set, rather than assuming that an arbitrary safe matching exists. Keep all 150 R40 audited Lean declarations unchanged until consolidation.

**General low-cut obstruction theorem.** Let H be simple, maximum degree <= l, and define D_H(S)=sum_{v in S}(l-d_H(v)), c_H(S)=|cut_H(S)|. For odd S, 2q=l-D_H(S)-c_H(S), where q=e_H(S)-l floor(|S|/2). Thus S is overfull iff D_H(S)+c_H(S)<=l-2. A minimal overfull set is connected: if no component of H[S] is overfull then summing the component edge bounds gives e_H(S)<=l sum floor(|C|/2)<=l floor(|S|/2). Consequently all minimal overfull sets occur as connected components after deleting at most l-2 edges, namely their cuts. Enumerate all deletion sets of size <=l-2, take components, compute the ORIGINAL graph cut and deficiency (not the deleted graph's), then retain the inclusion-minimal bad sets. This exactly identifies all minimal obstructions, not just sufficient witnesses. l<2 is automatic. This yields a polynomial-time decision procedure for each fixed l (degree depends on l), separate from exhaustive odd-subset enumeration. At l=3, every overfull S has q=1 and internal deficiency exactly 1, so every minimal witness is either an odd component with total deficiency 1, or an odd bridge shore having global deficiency zero. Conversely each such component or shore is overfull. DFS low-link bridge detection with accumulated shore sizes/deficiencies suffices for the decision in O(n+m) graph operations; the implementation additionally materializes bitsets and sorts candidates to return the full minimal witness list, so its entire listing runtime is not claimed linear. Two distinct minimal subcubic witnesses cannot intersect evenly and nontrivially by R27 uncrossing; odd intersection would give union excess >=2 (proper intersection has excess <=0), impossible at l=3. Thus they are disjoint. Each has at least 5 vertices by simple edge capacity, so at most two such witnesses occur at order <=11. At l=4, the disjointness conclusion fails: the R27 shared-vertex example has overlapping witnesses; the general cut algorithm still finds both.

**Local matching endpoint budget.** Let G have degree <=k and let M cover all degree-k vertices. For a candidate odd set S define A={v in S:d_G[S](v)=k} and B=sum_{v in S} max(0,k-1-d_G[S](v)). Every v in A is saturated globally and must use an internal matching edge. At all other vertices of S, each internal matching endpoint adds one to internal deficiency, whereas a crossing or absent matching edge does not. Thus the internal deficiency of (G-M)[S] at palette k-1 equals B+|(V(M[S]) minus A)|. In particular an overfull residual requires B+extra<=k-3. A graph-only lower bound on extra is obtained by minimizing that nonnegative internal endpoint cost over matchings covering all globally saturated vertices in S; saturation outside S and all tight-row conditions are relaxed. The recursive DP selects a still-uncovered required vertex, branches over its free neighbors, removes the pair and adds the number of internal endpoints outside A, or zero for a crossing edge. Edges with two optional endpoints can be omitted without worsening cost or coverage. Infeasibility or minimum cost exceeding k-3-B excludes the row. The DP is independently checked against full matching enumeration for all eligible atlas graphs through order seven and all eligible degree-four order-eight graphs, and for all larger and boundary controls. This criterion is independent of input colorings and applies to any k. In degree four the budget is only one, so B>=2 is impossible, B=1 permits no extra internal endpoints, and B=0 permits at most one. In particular when B=1 the vertices of A must be perfectly matched within A. These are necessary conditions for a residual obstruction, not a universal matching existence proof.

**Integration with R27.** Start with its entire set of possible minimal residual witnesses, before Lipschitz dominance. Drop rows failing the new budget test; recompute dominance among survivors (a removed dominating row cannot be used). Preserve all R25 tight-face requirements regardless of pruning. Optimize the same exact weighted objective using remaining positive-slack rows and validate selected matching against direct full residual odd-set checks; compare every exhaustively sampled matching's reduced feasibility against full feasibility and every actual minimal witness against the exact endpoint identity. The Edmonds marginal bound is still an explicit external theorem. All atlas rows retain their earlier sufficient guarantees; this is stronger constraint reduction, not new unrestricted coverage. If the first safe residual is noncolorable, search alternate safe matchings without using the input coloring. One larger control needed and received such a repair. Three critical catalog boundary graphs remain without safe matchings.

**Verification scope.** The 13,324 eligible non-overfull atlas representatives, 63 larger R38 controls and three noncolorable boundary cases are retained. The local stage independently enumerates all matchings for the atlas through order seven, degree-four order eight, and all larger/boundary controls; for other order-eight graphs only the selected matching is checked. A separate oracle enumerates all labeled graphs through order five at every palette 2..4 compatible with maximum degree, plus two disjoint near-cubic obstructions (with and without a joining bridge) and R27's two quartic residual controls. Direct odd-subset counts independently validate the cubic and general low-cut witness lists. This is a new exact Python candidate, not Lean certification or a universal safe-matching theorem.

## R43 — Complete quartic critical-profile coverage and sharper general charge

### Reduction and necessary profiles
For a non-overfull simple graph G of maximum degree four and order n<12, if G is not four-edge-colorable, choose an inclusion-minimal non-four-colorable edge subgraph C and discard its isolated vertices. By Vizing's theorem its maximum degree is four; C is connected (component colorings glue) and every vertex has degree at least two (a leaf edge extends any coloring of its deletion). Non-overfullness is inherited. For support order <=8 the existing R10/R15 exhaustive checks exclude C. For support order 9, 10 or 11 we use the following necessary conditions, conditional on Vizing's adjacency lemma (VAL).

Write a,b,c for the counts of degrees 2,3,4, D=2a+b, and r=a+b. VAL implies every vertex has at least two degree-four neighbors: if it has a degree-four neighbor, the oriented adjacency lemma supplies another; if not, any neighbor would force at least two degree-four neighbors. Thus degree-two vertices have no low-low edges, and degree-three vertices have at most one low neighbor. The low-low edges are a matching of size t among the degree-three vertices. A major vertex adjacent to a degree-two vertex has at least three other major neighbors, so has at most one low neighbor; other major vertices have at most two low neighbors. Counting the 2a degree-two incidences and 3b-2t degree-three incidences yields c>=2a+b and 4a+3b-2t<=2c (the former also follows from t<=b/2). D is even by handshaking.

On odd support, non-overfullness implies D>=4. On even support, for any edge uv, D>=2(4-d(u)+4-d(v)+1) from even missing-color parity after deletion (R09). In particular D>=4, and D>=6 when a>0 or t>0. In either parity r>=3: on even support the edge incident to a largest deficiency A requires D>=2(A+1), impossible with r<=2; on odd support, r<=1 violates D>=4, while r=2 forces two degree-two vertices. Delete an edge from a degree-two vertex to a major neighbor. Missing-color incidences are D+2>=6, each of four colors missing an odd positive number of times, so some color must be missing at three or more vertices. Only three vertices can be missing a color (the original two deficient vertices and the newly deficient major), so that color is missing at both deleted-edge endpoints, contradicting criticality.

If r=3, the low set is independent. For odd support, deleting a low-low edge would leave only three deficient vertices, and a repeated missing color would have to occur at both endpoints. For even support, if two low vertices with deficiencies p,q were adjacent and the third deficiency were z, then D>=2(p+q+1) forces z>=p+q+2. An edge incident to the third vertex implies D>=2(z+1), forcing p+q>=z+2, contradiction. For odd support r=3 the R37 sharper constraint also applies: put T=(D-4)/2. Delete a low-major edge. Missing colors occur at odd cardinalities and only four vertices can miss colors; precisely T+1 colors are missing at three vertices. The triples cannot contain both endpoints, hence contain both other low vertices. Varying the chosen low-major edge shows every low vertex has deficiency at least T+1. These conditions, n=a+b+c, c>=2, t<=floor(b/2), and t=0 for r=3 give precisely the 15 profiles enumerated by `profiles`.

### Exhaustive coverage, witnesses, independent controls
Relabel the a degree-two vertices first, then the b degree-three vertices, placing the t low-low matching edges in consecutive disjoint pairs. Each degree-four vertex has a mask of its low neighbors, either empty, singleton, or a pair of degree-three vertices. Sorting these masks is an allowed major-vertex permutation. For each nondecreasing mask sequence, enumerate every labeled simple graph on the c major vertices with residual degrees 4-popcount(mask). This covers all necessary graphs up to the described relabeling, without assuming any coloring. The independent ordered incidence recursion counts all mask sequences; multiplying each sorted sequence by c!/product(multiplicity!) recovers that count. A separate last-vertex recursion independently counts all labeled major-degree realizations for each sequence and is compared to the actual first-vertex enumeration. These counts cover fixed low labels and a fixed low-low matching, not the number of all labeled graphs with arbitrary low sets, and not a count of distinct isomorphism classes. Check all VAL orientations, connectedness, and all odd-set densities on connected candidates. For every non-overfull candidate construct a proper four-edge-coloring and verify every edge; its first color class yields a degree-saturating matching and cubic bridge detector verifies the residual is non-overfull. Independently enumerate matchings without using the coloring in the first 32 positive configurations of every profile. Totals: 248 sorted incidence sequences, 378,200 ordered sequences, 138,114 enumerated configurations, 295,501,380 weighted fixed-profile labeled realizations (independent counts agree), all 138,114 satisfy VAL, 138,102 connected, 138,088 non-overfull connected, all positively four-colored, 54,374 independent matching checks. No unresolved negative. This excludes all hypothetical 4-critical non-overfull supports of size <12 conditional on the cited standard graph theorems and prior finite coverage. Together with the order-eight check for delta<=3, this supplies computational coverage of all conjecture cases with delta<=4, not all graphs of order 11. No Lean-certified maximum order changes; a full formal coverage bridge is still absent. The checker recomputes witnesses rather than storing a massive list of individual color assignments.

### General-degree low-neighbor capacity and charge
For a k-critical simple graph of nonisolated support, let L be the deficient vertices, P the degree-k vertices, d(v) the degree, D the total deficiency. For each v in L let h(v)=|N(v) intersect L|. By VAL every vertex has at least two major neighbors, so h(v)<=d(v)-2. If v is adjacent to w in L, the oriented adjacency lemma gives d(v)-h(v)>=k-d(w)+1, hence h(v)<=d(v)+d(w)-k-1. Thus possible low neighbors have d(v)+d(w)>=k+2, and on even support additionally D>=2(2k-d(v)-d(w)+1) by the deletion-parity bound. Sort their possible degrees e_1>=...>=e_s. A graph-independent upper bound H_v on h(v) is the largest j satisfying j<=d(v)-2 and j<=d(v)+e_j-k-1 (or zero). If the low set has exactly three vertices and is independent by the parity argument above (general k, odd non-overfull or even critical support), set H_v=0. Indeed if a low vertex has h actual low neighbors, all of their degrees meet the bound for j=h, so the h-th largest possible degree does also. Each major vertex with low neighbors has at most min_{w low neighbor}(d(w)-1) low neighbors by VAL. Assign charge 1/(d(w)-1) to each major-low incidence. Total charge from a major is at most one; summing at low vertices gives the stronger necessary condition

    |P| >= sum_{v in L} (d(v)-h(v))/(d(v)-1)
        >= sum_{v in L} (d(v)-H_v)/(d(v)-1)
        >= sum_{v in L} 2/(d(v)-1).

The last expression was the R09 bound. All arithmetic uses exact fractions. Across sorted abstract profiles with 2<=k<=8, k+1<=n<3k, at least three deficient vertices, at least two majors, valid degree parity, the necessary total-deficiency lower bound and old charge bound, 66,726 survive the old bound; 45,125 survive the new charge bound, 21,601 additional exclusions. Independently enumerate possible neighbor subsets for every low vertex of each retained old-pass profile with r<=6 (45,963 capacity comparisons). Check the stronger inequality on all 36 deletion-critical atlas representatives through order seven and the three R29 non-overfull critical boundary cores; 59 actual low-vertex checks, three critical graphs have a strict improvement. These abstract exclusions are necessary-condition checks, not a proof of realizability or a full general-order proof. The quartic coverage and general bound are independent of the safe matching existence conjecture and will be consolidated in Lean at the next batch boundary, with external theorem premises explicit.

## R44 — Integer major incidence packing and quintic critical profiles

### General-order strengthening
Let k be the maximum degree of an edge-deletion-critical simple graph, P its major vertices (degree k), L its deficient nonisolated vertices, c=|P|, d_i the low degrees and h_i the low-low neighbor counts. Assume the Vizing adjacency lemma (VAL) as in R43. Every low vertex has at least two major neighbors; each major vertex touching a low vertex i has at most d_i-1 low neighbors in total. Given an upper bound H_i on h_i, choose d_i-H_i incidences from each low vertex to its major neighbors. Regard the selected incidences as tokens of capacity d_i-1, with each major column a bin. A bin containing a token of capacity q must have size at most q. Relax the distinct-low-vertex constraint within bins. The minimum number of bins in this relaxation is obtained by sorting all tokens increasingly and repeatedly taking the first min(q, remaining token count) tokens, where q is the first token's capacity. Proof: in any optimum, enlarge the bin containing the smallest token to that size by moving tokens from other bins (remove empty bins); then exchange tokens so this bin contains exactly the smallest tokens. Each exchange moves a larger-capacity token into another bin, which cannot decrease its capacity; the first bin retains the globally smallest capacity. Induction on remaining tokens proves optimality. Thus c is at least this integer greedy count; this dominates the unrounded charge sum, because each feasible bin has sum of reciprocal token capacities <=1. In addition c>=max_i(d_i-H_i), and each major column contains at least max(0,k-c+1) low neighbors by simplicity. Since every low vertex has a major neighbor, c>=k-min_i d_i+2; total available low incidences sum d_i must also be at least c max(0,k-c+1). These necessary conditions apply in general order and require no graph coloring input. For k=2..8 and k+1<=n<3k, use the R43 parity and charge filters plus R37's odd r=3 minimum-deficiency condition. Of 45,018 abstract profiles passing these prerequisites, 2,407 more are excluded (971 integer packing, 15 distinct-incidence, 1,407 column minimum, 14 total capacity; disjoint first-failure categories). The 107-profile difference from R43's charge-pass count is due to adding the R37 odd r=3 condition. Independent exhaustive partition minimization on 3,003 small token multisets verifies the greedy optimum; 39 actual deletion-critical controls verify the graph-derived constraints.

### Exact quintic low-component structure
For k=5, degree-two vertices have no low neighbor; degree-three vertices may have at most one low neighbor, which must have degree four. A degree-four vertex adjacent to a degree-three vertex has at most one low neighbor. Hence the low-induced graph is a disjoint union of degree-two and degree-three isolates, isolated edges of type (3,4), and paths (including singleton) and cycles (length >=3) on degree-four vertices. This follows from the R43 oriented inequality h_i<=d_i+d_j-k-1 for each low-low edge. The low-low graph is independent if r=3 (R36/R37). For even n also apply the endpoint missing-color bound D>=2(11-d_i-d_j). The component catalog enumerates every possibility up to permutations within the degree classes by the number of mixed edges and sorted (length, cycle flag) tuples. Independent labeled low-graph enumeration verifies the catalog for all profiles with at most six low vertices; the mathematical component classification covers larger profiles too.

For each low-component type let m_i=d_i-h_i. Each major vertex is specified by its distinct low-neighbor subset (mask). The mask has size between max(0,6-c) and min(d_i-1 over its members), with empty mask allowed when the lower bound is zero. All low-to-major incidences must have row sums m_i. The residual major graph must be simple with degree sequence 5 minus the mask sizes. Conversely, any such incidence matrix and any realization of this residual degree sequence give exactly the prescribed degrees and satisfy VAL: every major column has at least two major neighbors, all low vertices have at least two major neighbors, the low-low orientations are ensured by the component constraints, and major-to-low orientations are ensured by the column upper bound. This is an exact degree/VAL realizability test, not a criticality or non-overfullness test.

Enumerate sorted mask sequences up to relabeling major vertices and enumerate all simple residual major graphs by first-vertex recursion. Independently count ordered incidence sequences and major graphs using last-vertex recursion and multiplicity c!/product factorial(mask multiplicities). For support orders nine and ten all 20 degree profiles are covered: 432 sorted mask sequences, 48,073 ordered sequences, 9,954 graph configurations representing 6,831,399 fixed-low-component labeled instances (not distinct isomorphism classes). All are connected, non-overfull and explicitly five-colored. Earlier R10/R15 covers support order <=8. Thus every non-overfull graph of maximum degree five with order <=10 is five-colorable by the same deletion-critical reduction conditional on Vizing's theorem and VAL. This does not cover orders 11..14; the complete conjecture degree-four result remains R43.

For the entire n=9..14 quintic range, a separate exact incidence feasibility DP uses remaining row demands grouped by original degree, and the sorted history of major mask sizes. Permuting equal original degrees in the remaining-demand state does not affect possible future columns; history retains all information needed for the residual degree sequence. At each step enumerate allowed distinct low-neighbor subsets and decrease their demands. Prune by the relaxed integer packing and row/column capacity bounds. At the terminal state demand must be zero, and the residual major degree sequence must satisfy the Erdos-Gallai inequalities. Reconstruct actual labeled masks from successful states and produce a simple major graph by degree recursion; independently check actual degrees and every VAL orientation. All positive witnesses are explicit graph realizations, not claims of criticality. Compare DP feasibility to independent exhaustive sorted-mask and degree-count enumeration at orders nine and ten. The catalog contains 730 component types across 121 degree profiles. The packing/capacity bounds reject 386 types; exact DP rejects a further 33; 311 types have a verified structural realization. At orders 11..14 the remaining 290 types have not been exhaustively classified for colorability. New deductions await Lean formalization. No previous exact gate, Lean module or audit is weakened or removed.

## R45 — Nested major-column budgets and quintic orbit cover

For k-critical simple graphs under VAL, let c be the number of degree-k vertices, d_i the degrees of the deficient vertices and m_i=d_i-H_i their required major incidences (or use exact d_i-h_i if the low graph is known). For each threshold d=2,...,k-2, set A_d={i:d_i<=d}, and L_d=max(max_{i in A_d} m_i, greedy_pack of tokens of A_d), with the empty maximum zero. At least L_d distinct major columns must meet A_d: each row has distinct neighbors, and the R44 relaxed packing lower bound applies to selected incidences. Every such column has total low incidence count at most d-1 by VAL. If z_j denotes the actual number of low neighbors of major j, then 0<=z_j<=k-2 (including empty columns) and at least L_d columns have z_j<=d-1. Summing the identity sum_j z_j=(k-2)c-sum_{d=2}^{k-2} |{j:z_j<=d-1}|- |{j:z_j=0}| gives the necessary inequality sum_i m_i <= (k-2)c-sum_d L_d. In addition, simplicity implies z_j>=max(0,k-c+1); since every low vertex has a major neighbor, this lower bound cannot exceed min_i(d_i-1). Both restrictions are general-degree necessary conditions, not sufficient for criticality or graph existence. The independent oracle enumerates small actual incidence matrices and all row demands from two to their actual incidence count, checking the inequalities even for proper selected demands.

For order eleven at k=5, extend R44's exact catalog of low-component graphs. Enumerate all sorted major mask sequences for each fixed low-component representative. Independently count the ordered mask sequences and check the multinomial weights. Degree-preserving automorphisms of the fixed low graph act on the sorted masks, with a relabeling of major columns restoring sorted order. For each orbit representative enumerate all residual major graphs with specified degrees. Permutations of major vertices with identical masks preserve the cross incidences and act on the residual major edges. Explicitly generate the resulting edge-mask orbits, require each orbit to be a subset of the unprocessed enumeration, and remove it. Each representative covers the product of the two orbit sizes; multiplying by the mask multinomial counts fixed-component labeled instances. Independently count major degree sequences and require weighted totals to agree. These orbits need not be maximal graph-isomorphism classes; the subgroup reductions suffice for exact coverage. Every tested orbit receives an explicitly verified five-coloring, a directly checked overfull witness, or a disconnected-support rejection. A deterministic bounded coloring attempt is only a heuristic; on failure check connectivity and exact overfullness, and if neither excludes the representative invoke the complete existing coloring search. No timeout is accepted as a certificate.

This revision deliberately covers 15 of the 17 necessary order-eleven degree profiles, excluding the two most expensive profiles with low degrees (3,4,4,4) and (4,4,4,4,4). It does not claim all of order eleven. All preceding R44 checks and Lean audits remain mandatory. New results are computational and depend on the same Vizing premises; no formal bound promotion.

## R46 — Complete quintic order eleven and exact selected-incidence Hall test

For an odd graph on n vertices with maximum degree <=p and exactly p(n-1)/2 edges, every proper p-coloring consists of p near-perfect matchings. If p>0, total deficiency is p, hence some vertex v has degree <p. Every proper p-coloring contains a color missing at v, whose class is therefore a perfect matching on the other n-1 vertices. Conversely, if such a matching exists and its deletion is (p-1)-colorable, append a fresh color. This is an exact recursion: reject a residual violating the degree bound or tight edge count, select a deficient vertex deterministically, enumerate all perfect matchings of the remaining vertices by branching on an unmatched vertex (minimum available neighbors), and recurse. The palette-zero base requires no edges. Each successful factorization is independently checked as a proper coloring. Memoization keys the residual edge set and palette; no cutoff is used. The new routine is intended only for positive odd order and tight graphs. The small exhaustive independent control compares all tight simple graphs of orders three and five against the existing complete coloring algorithm, then tests the three R29 negative critical cores. All 289 controls agree, including 13 noncolorable cases.

For n=11, k=5, the two remaining R45 low-degree profiles (3,4,4,4) and (4,4,4,4,4) both have total deficiency five, so the recursion applies. Repeat the R45 exact low-component, incidence orbit, major orbit and independent weighted counting scheme on precisely these profiles. Six and eleven low-component types respectively complete the R44 catalog of 79 when combined with R45. The two profiles cover 394,283 configurations, 488,256,690 fixed-component labeled instances and 87,094 representative proper five-colorings; all configurations are colorable and no negative fallback was required. With R45, all seventeen necessary degree profiles and 769,069 configurations are covered; combined labeled counts 1,806,124,980 and explicit representative colorings 122,817. These are fixed-component labeled counts, not all labeled graphs or distinct isomorphism classes. Together with R44 and the complete earlier small-order gate, this proves the degree-five case through order eleven computationally conditional on the standard critical-graph reductions, not a Lean-certified theorem. Orders twelve through fourteen are not covered.

### Exact selected-incidence relaxation (general k)
Let d_i be the deficient degrees, c the number of major vertices, and m_i=d_i-H_i required selected distinct major neighbors of low vertex i. Select exactly m_i actual incidences at each row. A selected column with s entries may contain only rows with d_i>=s+1, because the actual column has at least s low neighbors and VAL gives actual size <=d_i-1. Put cap=min(k-2,r) for r low vertices. Thus there is a histogram H_s (0<=s<=cap) with sum H_s=c and sum s H_s=sum m_i. For any row subset A, necessarily

    sum_{i in A} m_i <= sum_{s=1}^cap H_s min(s, |{i in A:d_i>=s+1}|).

Conversely, for a fixed histogram these inequalities are sufficient for the selected-incidence matrix, by the integral max-flow/min-cut theorem: source-to-row capacities m_i, unit row-to-column arcs exactly when d_i>=s+1, column-to-sink capacities s. For fixed source-side row set A, independently minimize each column's cut contribution by placing it on whichever side costs less, yielding min(s,number of eligible rows in A). The cut condition gives a flow of value sum m_i, and equality of the total column capacity makes all columns full. This is a relaxation, not sufficiency for a graph satisfying VAL, since actual column sizes may exceed the selected sizes and the major graph must still be realizable.

For a fixed histogram, process degrees in decreasing order, storing for every accumulated number of selected rows the maximum demand minus capacity contribution. Within each degree group, only the highest q demands need be considered when choosing q rows; all have identical eligibility. On processing column size s, subtract H_s min(s,accumulated row count). Include all degrees above cap+1 in the first group. The maximum final deficit equals the maximum over all row subsets by induction on the groups; the empty set has deficit zero. The histogram is feasible exactly when this maximum is zero. Exhaustively enumerate histograms and reject a profile if all fail. The independent oracle enumerates concrete small selected matrices, all 44,858 row-demand vectors and 125,524 histograms, with 1,887,048 explicit subset inequalities; both feasibility and maximum deficit agree exactly. These checks use integer arithmetic only and introduce no Lean axioms.
The mandatory R46 abstract sweep is deliberately bounded at k=7 (k=3..7, k+1<=n<3k); the degree-eight sweep was not completed locally and remains a follow-up obligation, with all R45 degree-eight checks retained. Of 6,685 R45-surviving profiles in this range, 823 more fail the exact selected-incidence relaxation (13 at k=5, 98 at k=6, 712 at k=7); 5,862 survive. The exact histogram search evaluates 400,479 histograms. A passing profile is only compatible with the relaxed incidence conditions, not necessarily realizable as a critical graph.

## R47: Full-incidence histogram relaxation and partial quintic order twelve

For a critical simple graph with maximum degree k and c major vertices, let d_i be the deficient degrees and m_i=d_i-H_i the required major-neighbor counts (R43). Actual cross-incidence columns have sizes s in [max(0,k-c+1), min(k-2,r)], with r low vertices; every participating low row has d_i>=s+1. Let H_s be the column histogram, T=sum s H_s, and C(A)=sum H_s min(s, number of rows i in A with d_i>=s+1). Actual row degrees must lie between m_i and d_i. Thus sum m_i<=T<=sum d_i, T congruent to sum d_i modulo two (low-low edges use two incidences), and the residual major degrees k-s with multiplicity H_s must be graphical. In addition, for every row subset A,

    sum_{i in A} m_i <= C(A),
    sum_{i in A} d_i - C(A) <= sum_i d_i - T.

For fixed histogram these two Hall families are sufficient for the relaxed interval-demand matrix. First use the first family and integral max flow with row capacities m_i to meet every lower bound. Then increase source-row capacities to d_i. The second family says every cut has capacity at least T: fix the source-side rows A, minimize independently over columns, and obtain sum_{i outside A} d_i+C(A). Augment the initial integral flow to value T. Choose simple augmenting paths (no return to source); source-row flows cannot decrease, so all lower bounds remain satisfied. All columns are full and row upper bounds hold. A graphical major degree sequence can be realized independently on these columns. This is still a relaxation: the remaining low degrees need not admit a low-low graph satisfying VAL. No criticality, density or colorability claim follows merely from passing.

Enumerate all admissible totals and histograms, apply the two exact R46 maximum-deficit DPs and Erdos-Gallai major degree test. Of 5,862 R46 survivors through k=7, another 180 fail (2,27,151 at k=5,6,7); 5,682 remain. 1,098,530 full histogram evaluations. Independent oracle enumerates concrete small matrices, filters parity and graphicality, and compares all 85,105 interval demand vectors (26,558 feasible, 58,547 infeasible; 68,731 admissible matrices). k=8 remains outside this sweep.

Order twelve: exhaustively enumerate the thirteen explicitly listed TARGETS using the previous low-component catalog, weighted independent ordered-incidence counts and major-graph degree counts, partition by degree-preserving low automorphisms and equal-mask major permutations, and verify every representative coloring. The 85 low component types give 378 sorted incidence configurations, 474,330 ordered incidence configurations, 210,833 graph configurations, 538,067,580 fixed-component labeled instances and 39,046 representative five-colorings; four bounded-search failures recover using the exact fallback. Six profiles have no realizable incidence configurations. All other representatives are colorable, so no negative density classification is needed. The eight omitted profiles remain open within this project. These counts are not counts of distinct isomorphism classes or all labeled graphs. Complete computational degree-five coverage remains through eleven, conditional on the standard critical-graph reductions. The new results are not Lean-certified.

## R48 — Fifth-batch formal consolidation

The preceding R47 host log finished with build=0. R48 imports the new BatchFive module after BatchFour, preserving all 150 previously audited declarations. The new 34 audit targets are proof candidates, not yet certified. No extra axioms or admitted proofs are introduced. The full verification gate stays byte-identical; every previous exact stage remains mandatory.

R41: degree-maximal extensions exist by choosing a minimum deficit in the finite ambient edge universe. The exact difference of the two internal edge counts bounds the required deletions from any overfull row. A deletion-cover certificate is represented by a predicate on nodes: the root belongs, every non-overfull node has a coloring, and each overfull node has a chosen overfull row with all allowed deletion children outside the required base. For a non-overfull target containing the base, choose a node containing the target with minimum edge count. If it is overfull, some internal edge is absent from the target (hence from the base); the corresponding child still contains the target and has fewer edges, contradiction. Restrict the resulting leaf coloring. The graph-level `safe_or_core_extension` makes the R41 alternative to core avoidance explicit: either the residual is colorable, or a residual critical core containing a catalog member yields an original-graph coloring by the supplied extension cover. The catalog coverage and verified positive extension cover remain explicit hypotheses; their numerical verification is not converted into an axiom.

R42: the odd-set density equivalence uses the exact deficiency/cut count as premise; subcubic obstruction types, five-vertex minimum, packing and local endpoint budgets are formal arithmetic consequences. The DFS bridge/component detector and proof of the necessary internal-degree endpoint count are still computational/combinatorial work, not formalized here.

R43–R45: the local low-low VAL inequality is derived from the degree partition and the major-neighbor bound, with the quartic and quintic specializations. Major-column lower bound, aggregate incidence and nested threshold budget are formalized. The optimal greedy token grouping, graph-level charge derivation and full finite profile classification are not claimed Lean-certified.

R46: `color_class_strip` constructs the selected matching as a filtered edge set and reindexes the remaining colors with the chosen palette index removed. `deficient_vertex_missing_color` derives a missing color by finite cardinality of the incident edge set. In a tight graph the matching capacity and residual coloring soundness force a stripped class to have exactly floor(n/2) edges. Thus `tight_prescribed_matching_iff` proves the exact recursive existence criterion without an external matching decomposition theorem. For odd n, `tight_matching_unique_exposure` excludes a second exposed vertex using matching capacity on the complement of the two vertices. The exact Python factorization remains the computational realization; it is not extracted Lean code.

R46–R47: `incidence_column_capacity` proves directly on finite binary matrices that each chosen row subset meets a column in at most the smaller of its total size and the number of eligible selected rows. Sum and commute the finite sums to prove the lower Hall inequality, and bound the complementary row sum to obtain the upper cut inequality. `full_hall_deficit_iff` gives its equivalent deficit form. These are necessary inequalities for an actual matrix; the integral max-flow sufficiency and Erdős–Gallai theorem remain mathematical ingredients of the earlier Python classification, not formalized here. Low-low parity and the nested budget are additional explicit arithmetic lemmas.

New independent exact checks enumerate every labeled simple graph of orders 1–5, every subgraph of each degree-capped root through order 4 for deletion-cover soundness, prescribed-exposure matching candidates for tight odd graphs through order 5, and concrete small binary incidence matrices with all row subsets. All 1,099 graphs, 34,139 odd-cut rows, 16,290 deletion budgets, 1,039 cover paths, 664 prescribed-exposure branches, 999 matching candidates, 939 coloring lifts and 8,153 admissible matrix instances pass. The independent test compares both Hall bounds and their deficit form on 62,520 row subsets. The new stage is read-only; the recorded ledger was generated separately. The unchanged full verification script was attempted locally but Lake is unavailable in this environment. No certified-range promotion until the host completes the full gate.

## R51 — Exact joint low/major realization and additional quintic orbit cover

R49 repaired the subtype projection in R48 and the host compiled BatchFive, completed all 184 axiom audits and the cumulative Python gate. R50 is a redundant redelivery. The sixth batch begins with no modifications to certified Lean declarations.

For fixed palette k and critical support order n, let L be deficient vertices of original degrees d_i, c the major count, and h_i their actual low-low degrees. Retain all earlier profile restrictions, including the R43 upper bounds H_i, and enumerate 0 <= h_i <= H_i, d_i-h_i <= c, even sum h_i. Sorting h_i within identical d_i classes loses no realizations because the vertex permutation preserves the constraints. For even n put D=sum(k-d_i). Define a simple allowed low-edge graph J(h) by allowing ij iff max(h_i,h_j) <= d_i+d_j-k-1 and, for even n, D >= 2(2k-d_i-d_j+1). Necessity follows from VAL at each endpoint and the R09 even-support missing-color bound. The actual low graph must have exactly degree vector h and be a subgraph of J(h). Test this by recursively selecting an active vertex and enumerating every subset of its remaining allowed neighbors of size equal to its remaining degree, then decrementing these neighbors and removing the chosen vertex. If remaining degree exceeds available neighbors reject; induction on active vertices proves completeness. Odd sum and Erdős–Gallai graphicality also reject. No greedy choice of neighbors is accepted as complete.

For a realized h, m_i=d_i-h_i is now exact, not an interval. Enumerate major-column histograms N_s of length c and total sum m_i, with max(0,k-c+1) <= s <= min(k-2,|L|). The R46 Hall inequalities with exact row demands are necessary and sufficient for the binary cross matrix (integral max flow), with eligibility d_i>s. The major induced degree sequence consists of k-s repeated N_s times; use Erdős–Gallai to test graphicality. Together these conditions are necessary and sufficient for simultaneous realization of the specified low/major degrees, low-low adjacency constraints, VAL and the retained parity/endpoint restrictions on the profile domain: construct the three edge-disjoint parts independently on the same indexed vertices. Major-major VAL holds because a major has at least two major neighbors, low-major VAL holds because the column eligibility gives the required count and each low vertex has at least two major neighbors. This does not imply criticality, connectivity, non-overfullness or edge-colorability. Additional earlier necessary profile filters are retained. A surviving profile is not a conjecture counterexample. The max-flow and graphicality ingredients are mathematical prerequisites, not newly formalized Lean theorems.

Through k=6, the 911 R47 survivors become 778: exclusions 9 at k=5 and 124 at k=6 (none at k=4). Independent low-graph oracle directly enumerates all labeled simple low graphs for 806 small degree/parity profiles, comparing 33,251 degree vectors (8,657 feasible, 24,594 infeasible). The independent quintic component catalog and explicit cross-matrix recursion agree on all 121 profiles at orders 9–14, including 730 component arrangements and 96 structurally feasible profiles. These are necessary-condition realizability results only. Higher-degree sweep deferred.

Order twelve: the previously unclassified profile (2,3,3,4) has two low-component types, 20 sorted incidence configurations, 129,360 ordered incidence configurations, 18 low incidence orbits, 253,298 graph configurations and 1,584,935,520 fixed-component labeled instances. All 37,445 representative graphs have verified five-edge-colorings; one bounded-search failure is recovered by the existing exact fallback. Independent ordered incidence counts and independent major-degree counts agree with weighted orbit totals. R47+R51 cover 14/21 profiles; seven remain. Attempted additional (2,2,3) family exceeded the local execution limit, so no partial results are counted. The counts describe fixed-component labeled instances rather than distinct isomorphism classes. Degree-five complete coverage remains through order eleven conditional on Vizing premises. The new checker and ledger are read-only during verification. Earlier stages and all Lean sources are unchanged; no new formal promotion.

## R52 — Balanced exposure covers and efficient quintic orbit enumeration

R51 passed the host gate with build=0. The dashboard counts this as 2/8 because R50 consumed a redundant candidate slot. R52 is the second substantive candidate, occupying dashboard slot 3/8; consolidate at the actual dashboard boundary, not an assumed revision number. Preserve 184 certified Lean audit targets and all prior stages.

**Finite family.** For the (2,2,3) deficient sequence at order 12, all low vertices are independent by VAL. There is one low-component type, one sorted incidence vector, 7,560 ordered incidences, and 697,410 prescribed-degree major graphs. Partition by the major-column stabilizer, maintaining a set of unvisited masks but traversing its initial sorted list once instead of repeatedly taking min of the shrinking set. Every orbit is verified to lie wholly in the unvisited set; remove it exactly once. Independently count prescribed-degree graphs by the reverse recursion and count ordered incidences separately. All 15,868 representatives have proper five-colorings; the single bounded search failure is resolved by both exact recursive balanced factorization and the prior exact edge-coloring search. All 697,410 configurations are covered, corresponding to 5,272,419,600 fixed-component labeled instances (not an isomorphism count). Cumulative order-twelve coverage 15/21; degree-five complete coverage remains through order 11 conditional on Vizing premises.

**Balanced exposure cover.** Let G have n vertices and m edges, palette k>0, maximum degree <=k, deficiency a_v=k-d(v), m=kq+r with 0<=r<k. A proper k-coloring can be balanced by repeatedly swapping the colors on a surplus alternating path between a largest and smallest color class with size gap >=2 (R21); the sum of squares of sizes strictly decreases. Thus a balanced coloring uses k-r matchings of size q and r of size q+1, with exposed-set sizes n-2q and n-2q-2. Ignore zero quotas; if a positive class size exceeds floor(n/2) no coloring exists. Define F_s as the exposed sets S of size s with a perfect matching of G-S. Every balanced coloring yields nonnegative integer multiplicities x_S, satisfying sum_{S contains v} x_S=a_v and the two size quotas. Conversely, such a multiset is exactly a feasible relaxed exposure cover, but its matchings may reuse edges. It does NOT imply colorability. If any a_v=0 it cannot occur in an exposed set. For each A subset V, sum_{v in A}a_v <= sum_s quota_s * max_{S in F_s}|S intersect A|, with nonempty options needed for positive quotas. The exact DP subtracts one eligible set containing a vertex with remaining demand, decreases its size quota, and recurses; total demand equality and per-vertex slot upper bounds prune. Completeness follows by choosing a set containing the selected vertex from any feasible solution. All remaining zero demands allow only empty sets. Perfect matchings are enumerated by choosing a vertex and each available neighbor. Independent edge-subset matching enumeration and multiset enumeration check the options and cover DP.

**Critical deletion condition.** If G is k-edge-deletion-critical, every G-uv has a proper balanced k-coloring, and no class can expose both u and v, since adding uv in that color would color G. Apply the exposure-cover criterion to every deletion, with all sets containing both endpoints forbidden. Failure rules out criticality (not colorability). The code tests every deletion of small actual critical graphs and the three catalog boundary cores. For general G, the stronger exact coloring recursion chooses any deficient vertex v, enumerates every matching with one of the balanced sizes that exposes v, and recursively colors the residual with k-1 colors; if all vertices saturated, enumerate perfect matchings. Completeness: a balanced coloring has some class missing at v, and its deletion leaves a colorable residual; the residual may rebalance independently, so no original quota is required in the recursion. Soundness: each selected matching uses a fresh color, verify the final edge labels. The recursion reduces palette every time, including when an empty class is selected. This extends the tight odd R46 algorithm without relying on Edmonds. For k=0 only the empty graph is colorable.

**Even low deficiency pair theorem.** For even n, D=sum a<=2k, balanced classes expose either no vertices (k-D/2 classes) or two (D/2 classes). Make a compatibility graph on deficient vertices, edge uv iff G-{u,v} has a perfect matching (and this pair is not forbidden in the deletion test). A relaxed balanced exposure cover exists iff (i) G has a perfect matching when k-D/2>0 and (ii) the graph formed by replacing v with a_v independent clones and every compatibility edge with complete bipartite adjacency has a perfect matching. A matching on clones induces a multiset of compatible pairs with degree a_v; conversely allocate each incidence in such a multiset a distinct clone of its owner and pair the assigned clones. This allows repeated pair types, as required. Each component of the compatibility graph restricted to positive demands must have even total demand, and each bipartite component equal demand on its two shores. These are necessary and not asserted sufficient. The disjoint-triangles example with six unit demands passes all subset capacity inequalities but violates component parity and exact pair-cover feasibility. Exact clone PM (or Tutte's theorem) is an alternative to the exposure-cover DP in this case.

**Controls.** Enumerate every labeled graph on 1–5 vertices at its maximum degree (at least 1) and one additional palette where distinct: 2,193 graph/palette instances, 2,115 colorable and 78 noncolorable; balanced factorization agrees with independent generic backtracking. The exposure relaxation agrees on these small controls, but accepts all three non-overfull subcubic boundary cores, whose exact factorization correctly rejects them. Verify 447 actual critical deletion cases (67 small labeled critical graphs and three boundary cores), including endpoint-disjointness, and compare independent option and integer-cover searches for 5,317 deletions total. Among 4,870 deletion queries on colorable graphs, 2,358 fail the endpoint-disjoint relaxation (negative criticality controls, NOT noncolorability). Verify the pair-clone equivalence on 258 actual graph/deletion instances and 2,673 abstract pair compatibility/demand controls. The abstract subset-capacity-only condition has one false positive, removed by component parity. No broad profile exclusions from this new criterion are claimed. All new statements await Lean formalization; the existing cumulative stages passed remotely under R51 and are retained unmodified. The R52 stage and exact ledger are read-only in verification.

## R53 — Pairwise matching compatibility and critical Kempe-linked exposure cover

R52 passed the remote cumulative Python gate at dashboard slot 3/8. R53 is slot 4/8. The new order-twelve quintic profile (3,3,3,3) has eight major vertices and four independent deficient vertices. Enumerate all 130 sorted incidence arrangements (1,543,920 independently counted ordered arrangements), with 15 incidence orbit representatives. Under major equal-mask permutations, exact orbit partitions cover 1,529,808 configurations and 17,769,790,080 fixed-profile labeled instances; all 56,225 representatives have verified five-colorings, with no fallback needed. The cumulative 16/21 cover is conditional on the same Vizing premises as R43–R52; five order-twelve profiles and orders 13–14 remain open in the project. The weighted instances are not counts of distinct isomorphism classes or of all labeled graphs at this order.

**General theorem.** For a k-critical graph G and deleted edge uv, every proper k-coloring of H=G-uv has disjoint missing palettes at u and v. For alpha missing at u and beta missing at v, the component of u in the union of these two matching classes contains v: otherwise swap alpha and beta in that component and color uv with beta. Because each endpoint has precisely one incident edge of the two colors and misses opposite colors, the path has even length. Balancing the coloring by the R21 alternating-path argument preserves properness, so the statement applies to the balanced class sizes of R52. For each allowed exposed set S enumerate all balanced matchings exposing exactly S; define a symmetric relation on S,T by existence of two edge-disjoint such matchings, with the additional connected-endpoint condition if S,T expose opposite endpoints of uv. The actual balanced coloring induces an integer multiset of exposure masks obeying the R52 row demands and size quotas, and every unordered pair of distinct class occurrences lies in the relation, including repeated masks. Failure of this exact constrained multiset search certifies that G cannot be k-critical. Success is NOT sufficient for criticality or colorability: distinct pairwise witnesses may be inconsistent globally. The necessity proof does not assume any new external theorem beyond balancing and the elementary Kempe swap.

**Checks.** Enumerate all labeled graphs on 2–5 vertices at their maximum positive degree and all relevant deletions. Independent edge-subset enumeration checks the vertex-deletion perfect-matching groups; an independent alternating traversal checks the pair relation; direct multiset enumeration checks both pairwise and linked covers. All 5,317 queries (4,870 ordinary and 447 critical including 42 deletions of three non-overfull subcubic boundary cores) agree across implementations, with 24,579 matching options, 71,579 independent pair rows, and 10,634 independent cover comparisons. Directly check 585 actual alternating paths in balanced critical deletion colorings. R52 exposure-only accepts 2,959 queries including all 447 critical; pairwise disjointness alone does not improve these controls; the additional Kempe-link condition rejects 2,052 ordinary queries, leaving 907 total (447 critical and 460 ordinary). All 42 boundary deletion queries pass, as they must. No general-degree profile-count reduction is claimed. R53's integrated stage passed locally; previous stages were retained unmodified after remote R52 success. All new statements await Lean formalization, no certified bound promotion.

## R54 — Simultaneous Kempe cut budgets and globally consistent exposure partitions

R53 passed the remote Python gate at dashboard slot 4/8. R54 is slot 5/8. Order twelve: profile (3,4,4,4,4) has seven major vertices, seven canonical low-component arrangements, 2,424 sorted incidence configurations, 6,730,150 independently counted ordered incidences, 790 incidence orbit representatives and 200,020 major-graph orbit representatives. Explicit verified five-colorings cover all 1,083,281 configurations and 2,975,969,150 fixed-component labeled instances. No fallback was needed. Cumulative cover is 17/21 necessary profiles, conditional on the same Vizing premises as R43–R53. Four order-twelve profiles remain, namely (3,3,3), (3,3,4,4), (4,4,4,4), (4,4,4,4,4,4). Counts are not counts of all labeled graphs at this order.

**General theorem.** For a k-critical graph G, deleted edge uv, and balanced k-coloring of H=G-uv, let S_i denote the exposed vertices of matching class M_i. Let X separate u and v, p_i=(|X|-|X intersect S_i|) mod 2. The number c_i of M_i edges crossing the cut has parity p_i, since the remaining matched vertices in X occur in internal pairs. If alpha is missing at u and beta at v then their alternating path crosses the cut, hence c_alpha+c_beta>0. Equivalently, all u-missing colors have positive crossing count OR all v-missing colors do. Let A0 and B0 count the even-parity classes in these two palettes. Since the matching classes partition the edges, |delta_H(X)|=sum_i c_i >= sum_i p_i+2 min(A0,B0). This is a necessary cut condition on the exposure multiset alone, not a sufficient coloring criterion. For a stronger cut relaxation use the set C_i(X) of crossing counts attained by individual matchings exposing S_i, and require one count per class summing to the cut size, with one endpoint palette entirely positive. Exact finite sumset DP tests the disjunction. Separate choices may differ across cuts or overlap as edges, so this remains a relaxation. Finally require a simultaneous assignment of actual matchings to all class occurrences that partitions the edges and satisfies every opposite-endpoint Kempe link. This is equivalent to existence of a balanced deletion coloring with disjoint endpoint palettes and all such links. Necessity for criticality follows from R21 balancing and R53 Kempe swaps. Existence does not imply criticality (other colorings could extend). The MRV domain search explicitly checks disjointness and linkage for each selected matching against every remaining domain; the independent oracle enumerates partitions by first uncovered edge, with quotas and explicit alternating traversal. Empty classes handled explicitly. All successful partitions are verified as colorings, with exposure and linkage checks.

**Verification.** On the R53 baseline (4,870 ordinary and 447 actual critical deletions including 42 boundary deletions), ordinary survivors 460 -> 460 -> 400 -> 400 for pairwise, parity, cut-count, simultaneous stages. On additional controls (all 156 order-six atlas representatives and 66 every-sixteenth order-seven representatives; only colorable graphs or actual critical graphs contribute deletions), 1,705 ordinary and 79 actual critical deletion queries: ordinary survivors 465 -> 442 -> 396 -> 320. Thus 60 and 145 additional ordinary exclusions, not noncolorability certificates. All 526 actual critical deletions survive. 7,101 independent exact partition comparisons; 6,050 pair-compatible exposure multisets; 220,182 analytic cut rows; 220,008 independent attainable-cut-count comparisons; 22,214 actual critical-coloring cut rows; 3,026 verified linked partitions across tested multisets. Both graph and oracle stages use integer arithmetic and read-only verification. The new deductions await Lean formalization, all 184 certified declarations and ordinary full gate remain untouched. Earlier stages passed remotely under R53 and were not rerun locally. The R54 stages were executed separately and the integrated ledger checks use their actual computed outputs.

## R55 — Critical Kempe-recoloring closure and further quintic coverage

R54 passed the remote Python-only gate at dashboard slot 5/8; R55 occupies slot 6/8. Quintic order twelve: (3,3,4,4) has eight major vertices, two canonical deficient induced graphs, 198 sorted incidence arrangements, 2,115,120 independently counted ordered incidences, 77 incidence orbit representatives and 268,792 major-graph orbit representatives. Explicit five-colorings cover all 2,539,328 configurations and 26,397,866,880 fixed-component labeled instances, with six bounded-search failures resolved by independent exact fallback. The cumulative 18/21 profile cover is conditional on the same standard Vizing premises as earlier stages. The remaining order-twelve profiles are (3,3,3), (4,4,4,4), and (4,4,4,4,4,4). Orders thirteen and fourteen also remain open in the project. Weighted counts are not counts of distinct isomorphism classes or all labeled graphs of the order.

**General theorem.** Fix a proper k-edge-coloring of H=G-uv. Represent the coloring by its k matching masks, sorted to identify palette permutations. For each pair of distinct color occurrences, the edges of their union split into vertex-disjoint paths and cycles (and isolated vertices). Exchange the two colors on any nonempty connected component. At each incident vertex, every incident edge of the two colors belongs to that component, so properness is preserved; at other vertices nothing changes. The move is reversible, and reordering the palette cannot affect either properness or the availability of a common missing color. Thus a finite undirected recoloring graph on canonical matching tuples is well defined, including empty classes. If G is k-critical, no state reachable from any starting proper k-coloring of H admits a common missing color at u,v. If one does, assigning that color to uv gives a proper k-coloring of G. This provides a sufficient, explicit certificate of noncriticality from a linked deletion coloring. It strengthens R54's existential linked-partition test: a linked witness alone can coexist with an extendable witness in its recoloring component. Balanced starting classes follow R21; intermediate states are intentionally not restricted to balanced sizes. A closed component with no extension is not a proof of noncolorability or criticality, since other components may contain extendable states. A bounded incomplete search makes no negative claim. No general Kempe connectivity assertion is made.

**Verification.** Reproduce exactly the R54 baseline (4,870 ordinary and 447 critical deletions including the three subcubic boundary cores) and extended sample (1,705 ordinary and 79 critical deletions). Find one globally linked balanced matching partition where R54 accepts. BFS canonical states, at most 128 expanded states per query. Every popped state receives a proper-coloring verification; every nonterminal neighborhood is checked independently by vertex union-find, rather than edge-mask flood fill. Each positive extension is checked directly as a proper coloring of G. All 400 baseline and 320 extended ordinary survivors are eliminated, 718 at depth two and two at depth three. All 526 critical deletion controls have exhaustively explored components with no extension; no truncations occur. Total 6,728 expanded states, 6,008 independent swap neighborhoods, 29,235 directed distinct-neighbor checks (including self-neighbors after palette normalization), 5,912 balanced states. The 7,101 original queries reproduce R54's classification of initial linked feasibility. The new stage is read-only; the ledger is generated separately. The integrated ledger gate was checked against the actual separately executed stages; earlier cumulative stages passed remotely under R54 and were preserved rather than repeated locally. All new deductions await Lean formalization. No certified bound promotion.

## R56 — Unique star Hall obstruction, exterior recoloring and quintic coverage

R55 passed the remote cumulative gate at slot 6/8; R56 occupies slot 7/8. For degree five and order twelve, the profile (4,4,4,4,4,4) has six major vertices and 19 canonical deficient induced graph arrangements. There are 58,583 sorted incidences, 37,009,115 independently counted ordered incidences, 10,287 incidence orbit representatives and 325,979 major-graph orbit representatives. Explicit five-colorings cover all 1,936,116 configurations and 1,199,711,960 fixed-component labeled instances. One bounded search failure was repaired by the exact fallback. Cumulative cover is 19/21 conditional on standard Vizing premises; (3,3,3) and (4,4,4,4) remain, as do orders thirteen and fourteen. Weighted counts are not distinct isomorphism-class or total labeled-graph counts.

**Star theorem (general k).** Let G be a simple graph of maximum degree at most k, xy an edge, and phi a proper k-coloring of G-xy. Fix x, put F=G-x, and restrict phi to F. For each neighbor v of x let L(v) be the set of colors absent at v in F, so |L(v)|=k-d_G(v)+1. A proper coloring extending this exterior is exactly a system of distinct representatives of these lists. The original star gives a partial injection P assigning every row except y. Start alternating reachability at y: from any reached row, reach every color in its list and the owner of that color under P, if any. A reached unowned color gives an augmenting path and a full injection. Otherwise the reachable rows R contain y, and C=union_{v in R}L(v) equals the image P(R-{y}), because no reached color is unowned, the owner is reached, and the assigned color of every reached assigned row belongs to its list. Thus |C|=|R|-1. For any Hall-deficient subset T, the existing injection implies y in T and |union L(T)|=|T|-1; its union must equal P(T-{y}), so it is closed under the same alternating transitions and contains R. Therefore R is the unique inclusion-minimal Hall obstruction. For any v in R a simple alternating path to v moves the hole to v; conversely, a partial injection missing v outside R would match all of R into its |R|-1 colors, impossible. Hence R is exactly the set of possible hole locations under arbitrary star reassignment with fixed exterior. For critical G, augmentation is impossible. Writing r=|R| and p=k-r+1, all vertices in R have d_G(v)>=k-r+2, and all p colors outside C saturate R in F. These color classes are edge-disjoint matchings. Each odd S subset R needs at least one crossing edge per such class, so |cut_F(S)|>=p. This gives a necessary structural witness R for every oriented critical edge. The graph-only inequalities are necessary, not sufficient; the argument does not claim a new universal Vizing adjacency bound.

**Exterior rematching.** Exchange any two colors on a connected component of their union in F, then compute an exact list injection for the entire x-star. This need not be a Kempe move on G-xy itself, since the star is removed first. A successful lift is a direct verified k-coloring of G. Failure of all one-swap tests is inconclusive for noncolorability. On exactly the R55 controls, check both orientations for the 720 ordinary and 526 critical linked starting partitions. 400/400 baseline and 299/320 extended ordinary queries recover; the remaining 21 are already covered by R55, not new critical cases. All 526 actual critical deletions survive. 2,492 star queries, 544 direct lifts (orientation count), 1,948 initial obstructions, 5,061 distinct exterior swap checks, 861 verified swap lifts, 108,375 exhaustive Hall subset rows, 6,173 exact hole-location oracle rows, 8,848 odd-cut rows, 3,256 saturating color classes counted with multiplicity. The exterior swap neighborhoods are independently checked by union-find. Independent abstract enumeration of all lists for k<=4 with a canonical partial injection gives 9,542 instances, 8,201 augmentable and 1,341 obstructions; 131,478 Hall subset checks and 5,198 independent permutation-based hole queries. The newly added stages were executed separately; integrated checks were tested against their actual computed outputs, not by rerunning the entire cumulative gate. The verifier remains read-only and recomputes all new stages on the worker. Earlier gates passed remotely under R55 and are preserved. All new deductions await Lean formalization; R57 is the next full gate.

## R57 — sixth-batch consolidation (pending Lean certification)

The sixth batch contains six substantive Python research revisions R51–R56 and one redundant R50 subtype redelivery. R56 passed remotely at 7/8. R57 is the full consolidation, not another Python-only revision. The 35 new theorem candidates in BatchSix are all named in Audit.lean; all 184 previous audit entries remain. The ordinary gate is byte-identical.

R51: joint_internal_disjoint and joint_partition_degree_split give graph-level degree accounting of the two induced parts and cross graph. joint_low_edge_capacity, joint_degree_budget, and joint_handshake derive the local restrictions and handshakes given explicit adjacency/counting premises. They do not prove the exact degree-constrained subgraph algorithm complete.

R52: exposure_size_identity, balanced_class_quota, even_pair_exposure_quota and exposure_cover_mass verify the exact class-size counts and double-sum exposure identity. Balance existence via alternating paths and the deficiency-clone perfect-matching equivalence still require end-to-end formalization; these are not assumed as axioms.

R53–R55: ProperAssignment is the proper-coloring predicate on actual graph edges. component_permutation_proper proves that applying a palette permutation to selected edges preserves properness when every adjacent unselected edge is fixed by the permutation. ComponentStep records that closure witness and ComponentReach is an inductively defined finite sequence; component_reach_proper proves soundness by induction. reachable_free_color_extension and critical_reach_obstruction compose this with the previously certified edge-extension theorem. separated_component_extends explicitly shows how a selected component satisfying the boundary and endpoint conditions provides a common missing color. The graph connectivity construction that supplies a component satisfying the closure premises is not yet formalized. linked_palette_crossing, exposure_cut_parity, positive_even_crossing, crossing_sum_budget and simultaneous_cut_budget derive the R54 cut inequalities given the counted crossing parities and the pairwise crossing disjunction.

R56: star_assignment_glue and fixed_exterior_star_iff use actual edge assignments; incident_region_clique supplies the star-clique condition. The finite list union listPalette has a concrete injection bound one_hole_hall_lower, which yields defect one and the required unmatched row for every deficient subset. list_palette_submodular uses union/intersection cardinalities. one_hole_deficient_inter proves that intersections remain deficient under the one-hole lower bound. least_hall_obstruction minimizes the cardinality of a deficient subset; least_hall_from_partial derives the uniform lower bound from an actual partial injection rather than assuming it. The least set is contained in every deficient set and hall_obstruction_contains_hole proves necessity for any alternative hole. Existence of a deficient subset when no full injection exists and the converse hole-reachability construction remain obligations; the theorem is conditional on the explicit deficient-set witness. list_palette_member_bound, star_hall_palette_complement, star_hall_degree_budget, star_saturating_odd_crossing and star_saturating_cut_budget give the palette and count consequences. No new custom axioms or placeholders are introduced.

Independent R57 verification: exhaustive labeled graphs on 1–5 vertices (1,099), all their vertex partitions and all deletion colorings produced by the exact coloring oracle. 33,866 handshakes, 168,146 degree splits, 1,021 exposure-mass and balanced-quota checks, 24,798 component-boundary and proper-swap checks, 7,625 separated-component coloring lifts, 25,784 crossing parity rows, 8,556 simultaneous cut bounds, 102,404 actual star-injection checks, 10,610 fixed-star Hall comparisons. Exhaustive abstract list families with 1–4 rows and 1–3 colors (5,050), with a separate enumeration of every possible hole: 136,556 one-hole subset rows, 3,433 least obstructions and exact hole-set checks, 28,057 deficient intersections and submodular rows. The independent stage is required in the cumulative gate, not a substitute for Lean.

Cumulative R47/R51–R56 ledger: 19 distinct necessary quintic profiles out of 21, 8,250,074 graph configurations, 55,738,760,770 fixed-component labeled instances, 943,375 representative proper five-colorings, 48,009,555 ordered incidence arrangements. These are not all labeled graphs or distinct global isomorphism classes; the finite classification remains conditional on Vizing upper and adjacency premises, and its coverage proof is not certified by Lean. The remaining profiles are (3,3,3) and (4,4,4,4). R57 adds no profile coverage. All earlier exact stages remain mandatory. Local full gate failed before compiling because Lake is not installed; remote certification pending.

## R58 — paired Hall exposures and partial quintic orbit coverage

R57 passed all 219 named Lean axiom audits and the cumulative full verification gate remotely. R58 starts the seventh hybrid batch (1/8); no Lean source is changed.

**Finite coverage.** For n=12, k=5, three deficient degree-three vertices must be independent by the retained adjacency constraints. The nine degree-five vertices have a sorted sequence of incidence bitmasks into these three vertices. Of 23 feasible sorted incidence sequences, seven are covered by three full low-permutation orbits represented by (0,0,0,0,1,3,5,6,6), (0,0,0,1,1,1,6,6,6), and (1,1,1,2,2,2,4,4,4). Their major-graph degree counts and fixed-label multiplicities are independently checked. Equal-mask permutations partition the corresponding major graphs. All 10,806 representatives receive valid five-edge-colorings, covering 2,322,288 configurations and 6,828,766,560 fixed-component labeled instances; 82 bounded attempts required exact fallback. The independent total configuration count for all 23 incidence sequences is 8,706,744; 6,384,456 remain unclassified in this profile. The (4,4,4,4) profile remains unclassified. The cumulative number of complete profiles stays 19/21, conditional on the Vizing upper/adjacency premises; no claim of full order-twelve coverage. Weighted counts are not distinct global isomorphism classes.

**Paired Hall exposure theorem.** In the notation of R56, let G be a simple k-critical graph (maximum degree <=k), xy an edge, phi a k-coloring of G-xy, F=G-x, R the unique least Hall-deficient neighbor set, r=|R| and U=union L(R), |U|=r-1. Each list is nonempty, so r>=2. Every alpha in U belongs to at least two lists: if it appeared only at v, deleting that row would yield a proper subset with union size <=r-2, a contradiction to minimality. Choose beta unused at x in phi; at least one exists, and beta is outside U since U is precisely the set of colors assigned to R except the hole. For any v in R missing alpha in F, beta is present. The alpha-beta exterior component is a path starting at v. If its other endpoint w is outside R, choose an injective assignment of R-{v} to U (possible by minimality and Hall), preserving all original assigned star colors outside R. The color alpha is assigned only in R-{v} and beta nowhere. Swapping the path changes missing palettes only at v and w; at v it makes beta available. At w neither alpha nor beta is assigned to the star, since w is outside R. All remaining assigned star colors are still valid. Assign beta to xv and obtain a proper coloring of G, impossible. Thus w lies in R; since beta is present throughout R, w too misses alpha. These paths pair the alpha-exposed vertices of R, with odd path length. This holds for every alpha in U and every beta unused at x. Every color outside U has zero exposures on R. Therefore all exposure multiplicities in R are even. In particular sum_{v in R}(k-d_G(v)+1) is even and >=2(r-1). For r=2 both degrees are k; for r=3 the two colors each appear exactly twice, so the three list sizes are 1,1,2 and degrees k,k,k-1. For each color i, its matching crosses R with parity r modulo 2 because it covers r minus an even number of vertices there. If r is odd, |cut_F(R)|>=k, improving the R56 bound k-r+1 by r-1, and |cut_G(R union {x})|>=k+d_G(x)-r. If r is even, every color crosses R an even number of times. The theorem is necessary for criticality, not sufficient, and does not prove that arbitrary exterior swaps solve all cases.

**Checks.** Same 7,101 deletion controls as R54-R56, including 526 actual critical deletions and 720 ordinary linked candidates. Both orientations yield 2,492 star queries, 544 direct extensions, 1,948 initial Hall obstructions, 9,345 oriented alternating-path checks against an independent vertex-set traversal (8,802 paired, 543 escaping with valid explicit lifts), 364 stars with at least one escaping path, 1,584 closed star obstructions, 940 size-two and 296 size-three closed obstructions, 5,397 color-cut parity rows, 320 strengthened odd Hall cuts. Direct and escaping-path lifts recover 605/720 ordinary linked deletion queries; the remaining 115 were already resolved by R55. All 526 actual critical deletions survive. Independent finite enumeration and both control stages ran locally; integration was checked using actual computed outputs. Earlier cumulative checks passed remotely under R57 and are preserved, not rerun locally. New theorem awaits Lean formalization at the next consolidation.

## R59 — exterior Hall deficiency and minimum-mass exposure trees
R58 passed remotely, candidate 1/8. R59 is candidate 2/8 of the seventh batch. The new selected sorted incidence mask tuple (0,0,0,1,2,3,4,5,6) is a singleton low-permutation orbit disjoint from all R58 selections. It covers 266,688 configurations, 16,129,290,240 fixed-component labeled instances, 60,480 ordered incidences, and 46,442 verified representative five-colorings, 439 bounded failures recovered by exact fallback. Combined R58/R59: 8/23 feasible sorted incidence sequences, 4/8 low-permutation orbits, 2,588,976/8,706,744 configurations. 6,117,768 configurations of this profile remain; (4,4,4,4) also remains. 19/21 full profiles, conditional on Vizing upper/adjacency premises. These counts are not distinct global isomorphism classes.

**Theorem.** Work on the nonisolated support of a simple k-critical graph G, with center x, least Hall obstruction R of size r, and exterior F=G-x. Let a_v=k-d_G(v), D=sum a_v, a_R=sum_{v in R} a_v. By R58, every color is absent an even number of times in R. Let O=V(G) minus (R union {x}). The missing-incidence count in O is T=D-a_x-a_R+d_G(x)-r; an exterior vertex has missing count a_v+1_{v adjacent x}. Each color has total exterior missing count congruent to |V(G)|-1 mod 2. For even order, every color misses at least one vertex in O, so T>=k, equivalent to D>=2a_x+r+a_R. With R58 a_R>=r-2, D>=2a_x+2r-2. At equality T=k, every color misses exactly one vertex in O. For odd order, every color misses an even number in O, hence T is even and T>=2 max_{v in O}(a_v+1_{v adjacent x}) (max empty=0). This is a necessary condition, not a proof of criticality.

If mass sum_{v in R}(a_v+1)=2(r-1), each of the r-1 palette colors has exactly two distinct missing vertices in R. Use those unordered pairs as auxiliary edges labeled by colors, initially allowing parallel edges. If disconnected, each proper component S of the auxiliary graph sees only its internal edges/colors, and Hall minimality forces at least |S| of those colors. Summing over components contradicts r-1 edges. Thus the multigraph is connected with r-1 edges, hence a simple tree T with d_T(v)=a_v+1. This is a tree of missing-color incidences, not necessarily a subgraph of G. At both even-order equalities, each of the r-1 tree colors has exact exposure pair in R and one vertex w in O, so F minus that pair and w has a perfect matching. Each of the k-r+1 remaining colors has only one exposed vertex w in O, so F-w has a perfect matching. For each candidate tree with the required degrees, build lists of such w for every color slot. Require exact multiplicities a_w+1_{w adjacent x}. The DP for quota assignment and independent clone bipartite augmenting matcher agree. Existence is necessary but not sufficient: chosen matchings may share edges. For every oriented edge enumerate all R containing its other endpoint. First enforce the paired Hall degree/parity and cut conditions; then exterior deficiency; then at simultaneous even-order equalities the tree-quota condition. If no R survives an orientation, G cannot be k-critical. No exclusion is a noncolorability proof.

**Checks.** 1,679 connected nonisolated graphs through order seven, deterministic every-sixteenth order-eight atlas sample and three critical boundary cores; 65 satisfy VAL, 64 survive paired-Hall, 37 survive new deficiency budget and tree quota. All 29 actual critical graphs preserved. 1,694 oriented edge tests, 6,645 paired sets, 4,536 budget sets, 618 simultaneous equality tree candidates, 4,658 independent perfect matching comparisons, 618 independent quota checks. The main sample yields no further tree-quota exclusions; targeted non-VAL graph n=6 edges (0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4), orientation 3->1, passes first two stages but fails tree quota. Independent Prufer degree count formula (r-2)!/prod(d_v-1)! checked over all 637 positive degree sequences for 2<=r<=7, totaling 18,248 trees; 5,120 abstract three-slot quota comparisons (1,351 feasible, 3,769 infeasible). Actual coloring controls exactly repeat R58's 2,492 stars and 1,584 closed obstructions; 97 even-support and 1,487 odd-support, 91 simultaneous equalities, 1,403 minimum-mass trees, 3,486 tree degree rows, 5,397 exterior color rows; all 526 critical deletions and 1,052 orientations preserved. New stages independently executed locally and integration tested using their actual results; earlier cumulative stages passed remotely under R58 and are preserved rather than rerun locally. No Lean changes or promotion; new deductions await consolidation.

## R60 — Hall-tree matching domains and cut spectra
R59 passed the remote cumulative gate (candidate 2/8, build=0). R60 is candidate 3/8. The selected mask tuple (0,0,1,1,1,2,4,6,6) is a complete orbit of three sorted incidence sequences, disjoint from R58/R59. The 1,267,200 configurations, 19,160,064,000 fixed-component labeled instances and 45,360 ordered incidence arrangements are independently counted, and all 19,016 representative five-colorings verified without fallback. Combined R58–R60 covers 11/23 feasible sorted sequences, 5/8 incidence orbits and 3,856,176/8,706,744 configurations. The remaining 4,850,568 configurations of (3,3,3) and the (4,4,4,4) profile are not completed. Full profile count remains 19/21, conditional on Vizing upper/adjacency premises.

**Tree cut theorem.** Use the R59 minimum-mass Hall tree T of a k-critical graph on its nonisolated support. Each tree edge is an exposure pair in R for a distinct color, and all other colors have no exposure in R. For any S subset of R, t=|cut_T(S)| is exactly the number of colors having an odd number of exposures in S. A matching covers |S| minus its exposure count in S, equal to twice its internal edge count plus its crossing count. Thus the sum of minimum parity-required crossing counts is t when |S| is even, and k-t when |S| is odd. In particular the original exterior cut must have at least that size. This is not a claim that the Hall tree embeds into G.

For a fixed candidate tree, enumerate the exterior matching domains for each exposure-pair color and the k-r+1 empty-exposure colors. Domains match precisely R minus the prescribed exposed pair, cover every degree-k vertex of F outside R, and have at most T_out-(k-1)*p outside exposed vertices, where T_out is total outside exposure incidence and p=(n-1) mod 2. The latter follows because every other color has at least p outside exposures. At simultaneous even-order equalities enforce the exact singleton outside exposure quotas of R59 on the same tree. Each edge of F must occur in at least one color slot's domain; an edge mandatory in two slots precludes a partition. For every cut C of F (enumerating one representative of complementary subsets), define P_i(C)={|M intersect C|: M in domain i}. Since the actual coloring partitions E(F), the cut size must lie in the exact integer sumset of the P_i(C). Bitset convolution is independently compared with explicit set convolution. The matching enumeration by greatest-remaining-vertex recursion is independently compared with least-vertex recursion. Actual exterior color classes are checked directly against these domains and all cut totals. Passing each cut independently does not guarantee a single globally consistent choice of matchings, so these are necessary constraints only. Nonminimum-mass Hall sets retain all R59 conditions without new filtering.

**Checks.** On the same 1,679 connected graphs, including the deterministic order-eight sample and three boundary cores, 65 VAL graphs and 1,694 orientations, R59 and R60 retain the same 37 graphs and 1,372 orientations. 4,392 candidate minimum-mass trees tested, 4,388 pass; four fail edge-domain coverage/mandatory-edge conditions, none additionally fail cut spectra after passing those. 29 actual connected critical graphs retained. 11,350 graph-only matching domains, 89,742 matching options, 204,748 exact graph-only cut sum comparisons. All 1,403 actual minimum-mass Hall trees pass, including all actual critical deletion controls (526, 1,052 orientations); 3,486 actual matching domains, 8,723 options, 48,864 actual cut rows. Combined 39,316 tree parity rows and 253,612 cut comparisons. Targeted non-VAL graph n=6 edges (0,1),(1,4),(1,5),(2,3),(2,4),(2,5),(4,5), orientation 1->4, passes all three R59 stages but fails R60 because its only candidate tree fails the edge test. Independent abstract convolution cases: 8,649, 4,773 feasible, 652 unattainable totals lying inside the min-max interval. New stages executed locally and the integration gate checked against their computed outputs. Earlier cumulative stages passed remotely under R59 and were preserved, not rerun locally. The new deductions await Lean formalization; no change to certified bounds.

## R61 — globally consistent Hall-tree partitions (seventh batch 4/8)

R60 passed the remote cumulative Python gate (build=0, 3/8). R61 covers the sixth complete low-incidence permutation orbit of (3,3,3), seed (0,0,0,1,1,2,5,6,6). Independent degree counts, ordered incidence multiplicities and disjoint orbit ledgers certify 1,600,128 configurations, 24,193,935,360 fixed-component labeled instances, 90,720 ordered incidences, 12,166 verified representative five-colorings, six exact fallback recoveries. Cumulative partial coverage is 5,456,304/8,706,744; 19/21 full profiles. The remaining two incidence orbits and profile (4,4,4,4) are not yet classified.

For a minimum-mass Hall tree of a critical deletion star, retain R60's exterior matching domains. An actual exterior coloring chooses one matching per slot with pairwise disjoint edge masks and full edge union. This is an exact partition test for the prescribed domains, not merely separate cut spectra. Once fixed, the r-1 tree colors must be assigned to R except the hole; each tree edge color is available at exactly its endpoints, and rooting the tree at the hole assigns each edge color to its child, yielding the required injection. All remaining star edges on Q=N(x)\\R must use distinct zero-R-exposure colors Z available at their other endpoints. For each zero-slot color beta, mark it bad if for any tree color alpha the alpha/beta exterior component from one of alpha's exposed vertices in R does not contain the other. Any bad beta left unused at x contradicts criticality by the R58 escape recoloring. Hence the outside assignment must consume every bad beta. In particular |bad|<=d(x)-r; if Q is empty every zero-slot color must link every tree pair. This is necessary for criticality, not sufficient. Nonminimum-mass Hall sets retain R59 conditions. The MRV exact partition recursion is independently compared with fixed-slot exhaustive disjoint enumeration; star injections with required colors are independently compared with explicit permutations, and the alternating component checks with independent vertex closure. Actual witnesses are checked against the full matching domains and required-color assignment, without needing to repeat the R60 cut tests on those actual witnesses.

Controls: connected atlas through order six with maximum degree <=4, plus three R29 boundary cores (111 graphs, 20 VAL graphs, 362 orientations). R60-compatible 8 graphs/220 orientations -> 7 graphs/160 orientations; all seven actual critical graphs retained. Of 386 candidate trees reaching exact partition search, four have no partition, 76 have a partition but no compatible outside assignment, 68 have an outside assignment but no assignment satisfying all free-color pairings, 238 pass all stages. 6,278 MRV nodes, 7,014 independent oracle nodes, 1,858 partition witnesses and 5,302 closure-pair checks. Separate actual-coloring controls: exhaustive labeled through order four, every fourth order-five and order-six atlas representative, plus all three boundary cores. 234 star queries, 164 closed minimum-mass trees, all 164 verified directly, 72 actual critical deletions and 144 orientations preserved. The larger original R60 graph and actual control collections exceeded the local time budget for this new stage; these are explicitly smaller controls, not claims of full R60 sample reclassification. Previous stages are unchanged and were remotely verified in R60. New stages were run individually locally and integration ledger checked against computed outputs; no full cumulative rerun or Lean promotion.

## R62 — seventh hybrid batch (5/8)

For any least Hall-deficient row set R, each color-indexed exposure hyperedge is nonempty even by R58. The r-1 hyperedges satisfy dual Hall expansion: any nonempty color subset A meets >= |A|+1 rows. Indeed the complementary rows have at most r-1-|A| incident colors, so primal Hall on proper row sets implies the inequality (including full union). Conversely if a nonempty proper row set violates primal Hall, the complementary colors meet <= r-|S| rows and number >= r-|S|, contradicting dual expansion. Positive row degrees and prescribed list cardinalities enforced. For S subset R, t counts hyperedges with odd intersection; parity gives exterior cut >= t for even S and >= k-t for odd S. Matching domains extend R60 to arbitrary exposure hyperedges, including coverage and mandatory-edge tests; no exact global partition is claimed. Enumerate all sorted even hyperedges through r=5, independent exhaustive multiset oracle checks dual/primal equivalence and profile realization. (1,1,3,3) is infeasible: mass 8 forces one full hyperedge and two identical pairs. 3,151 abstract hypergraphs, 1,622 expanding, 1,114 profiles, 535 mass-admissible, 70 rejected; 416 feasible nonminimum profiles. Graph controls same 1,679 as R59, 65 VAL graphs, 1,694 orientations. Unique center/set queries (not oriented multiplicities): 1,873 baseline sets, 1,862 exact sets, 30 nonminimum, 11 sets of size >5 conservatively bypassed. 1,858 pass hypergraph/parity, 1,856 pass domain screen. 37 graphs remain; 1,372 -> 1,370 orientations relative to R59, all 29 actual critical graphs preserved. This does not claim improvement over R61 on its different sample. Actual R61-sized controls: 234 stars, 164 closed obstructions (all minimum mass), 968 cut identities, 164 domain checks and 72 critical deletions/144 orientations preserved. Larger actual control run exceeded local time budget; reduced collection as in R61. New stages individually executed, integration checked against computed outputs, cumulative earlier gates preserved and remotely passed R61. Seventh quintic orbit seed (0,0,1,1,2,2,4,5,6), 1,267,200 configurations, 55,218 colorings, 136,080 ordered incidences, 57,480,192,000 fixed-component labeled instances, two exact fallbacks. Cumulative 6,723,504/8,706,744; final orbit and (4,4,4,4) unresolved. No Lean promotion.

## R63 — seventh hybrid batch (6/8)

R62 remote Python build=0, candidate 5/8. R63 closes the final (3,3,3) incidence orbit (0,1,1,1,2,2,4,4,6), with 1,983,240 configurations, 29,366 representative five-colorings, 45,360 ordered incidences, 29,986,588,800 fixed-component labeled instances, zero exact fallback calls. Independently reconstruct all 23 sorted incidence configurations and their degree-count weights, check disjointness and equality of the union of R58–R63 incidence orbits with the full incidence set, and reconcile 407,400 ordered incidences. Total (3,3,3) coverage 8,706,744 configurations, 173,014 representative colorings, 153,778,836,960 fixed-component labeled instances. 20/21 complete profiles, conditional on Vizing upper and adjacency premises; (4,4,4,4) outstanding. Cumulative order-twelve configurations 16,956,818.

Free-palette packing: let F=G-x in a critical deletion coloring, R the least Hall-deficient neighbor set and U its r-1 colors. Each unused center color beta is absent from U and saturates R in F. Its matching is in the zero-exposure domain D0, subject to the exterior missing-count restrictions of R62. For every alpha in U, its actual matching belongs to the matching domain D(E_alpha), is disjoint from beta, and each component of the union meeting E_alpha contains exactly two E_alpha vertices: these vertices have degree one in the union, and the escape-path recoloring proves the second endpoint remains inside E_alpha. Thus define B subset D0 by retaining a matching b iff for each nonzero exposure slot p some a in D(p) is edge-disjoint from b and every component meeting p contains exactly two p vertices. All q=k-d_G(x)+1 unused colors must belong to B simultaneously. Their matchings are pairwise edge-disjoint, so exact packing of q elements of B is necessary. The packing test alone is not a full partition or criticality characterization; different free-color witnesses may require incompatible alpha matchings. Empty matchings may repeat in the abstract packing routine, though a nonempty R prevents empty zero-slot matchings in the graph setting. Independent vertex-component parity oracle agrees with edge-mask traversal for valid disjoint matching domains; parity suffices in that domain because each component has at most two exposed endpoints. The exact disjoint packing recursion is compared with combination enumeration on domains of at most 32 options (all observed successful-domain queries). 1,104 abstract domain/quota controls, 182 count-only false positives. Graph controls: connected atlas through six, every eighth order-seven representative, k<=5, and three boundary cores. 234 graphs, 28 VAL graphs, 574 orientations, 365 candidate sets after R62-style domain screen; 353 survive free-palette packing, 376 -> 368 orientations, 13 surviving graphs unchanged, all 12 critical graphs preserved. All 12 set exclusions arise from no compatible free options, not the subsequent packing stage. Actual controls retain the R62 smaller collection: 164 closed Hall obstructions, 202 actual free colors checked, 72 critical deletions preserved. Actual witnesses are minimum mass; a separate explicitly constructed noncritical order-13 exterior coloring with list sizes (1,2,2,3), exposure masks 10,12,15, verifies the nonminimum-mass case with a four-vertex hyperedge, one free matching, 236 paired checks. No claim of nonminimum critical witnesses or improvement over R61's global partition search. R63 new stage tested locally; prior cumulative stages preserved after R62 remote success. No new Lean certification.

## R64 — first candidate after explicit full-gate reset

R63's supplied log is an explicit local full verification, not a Python-only run: 1,999 Lean jobs completed, all 219 audits passed, R63 and cumulative Python checks passed, exit 0, and the hybrid batch reset. No R58–R63 new Lean declarations were introduced by that run. R64 retains the entire formal baseline and starts the new Python-only batch rather than assuming the previous 7/8 boundary.

Final quintic order-twelve profile (4,4,4,4): even critical endpoint inequality forbids all low-low edges at D=4, leaving one low component arrangement (four isolated deficient vertices). Enumerate all 873 sorted incidence configurations, partition into 69 low-permutation orbits, and independently count 13,387,570 ordered incidence arrangements. For each sorted mask representative, use the subgroup of low permutations stabilizing the mask multiset, lift each to a bijection of major positions respecting the transformed masks, and compose with permutations within equal-mask blocks. The resulting major-graph orbits are valid graph isomorphisms of the entire low/major graph. Enumerate all prescribed major degree graphs with independent degree-count recursion, verify orbit membership and weighted counts, and verify a five-edge-coloring of each representative (one bounded failure resolved by exact balanced factorization and independent coloring). 4,913,949 configurations, 70,243,857,390 fixed-component labeled instances, 79,446 colorings. Independent incidence/degree count and previous disjoint orbit ledgers reconcile all 21 required profiles: 21,870,767 configurations, 279,761,455,120 fixed-component labeled instances, 1,195,835 representative colorings, 61,804,525 ordered incidences. Counts are weighted within fixed low-component arrangements, not a count of distinct graphs on all labeled vertices. All are colorable; no new overfull or disconnected cases. Conditional on the standard Vizing upper-bound and adjacency premises; degree-five computational coverage through order twelve, not Lean-certified finite enumeration. Orders thirteen and fourteen remain.

R64 joint packing: let F=G-x, R least Hall obstruction, U its obstructing palette, q=k-d_G(x)+1. Choose q free matchings from the zero-exposure domain and a matching for each labeled nonzero exposure slot. All q+|U| choices must be pairwise edge-disjoint. For each free/exposed pair the union's alternating components must internally pair all endpoints of the exposed slot. Necessity follows by taking the actual exterior color classes of a critical deletion coloring and using R58's escape argument. Compared with R63, this simultaneously enforces consistency across all free-color witnesses and across exposed slots, including repeated hyperedges. Remaining zero-exposure colors that are used at the center are not included, so this is a necessary relaxation, not a complete partition or criticality characterization. MRV plus pairwise propagation is exact for these constraints and independently checked by fixed-slot enumeration; actual witnesses directly checked with both component implementations. Abstract deterministic 2,400 sampled domain controls: 620 R63-compatible, 379 joint-compatible, 241 strict exclusions. Same R63 graph collection: 234 graphs, 574 orientations, 353 R63-compatible sets -> 349 jointly compatible; four set exclusions, no extra graph or orientation exclusions; 12 critical graphs preserved. All 164 actual Hall witnesses and 72 critical deletions preserved; the existing synthetic nonminimum-mass example passes. The new integrated stage ran locally, including full ledger reconciliation. Earlier cumulative stages passed in R63 and were not rerun locally. No new Lean promotion.

## R65 — balanced exterior quota constraints and first order-thirteen coverage

R64 passed the cumulative Python gate at candidate 1/8. R65 is candidate 2/8 after the explicit R63 full-gate reset; 219 previously audited declarations and full gate unchanged. Selected nine of the 29 necessary order-thirteen profiles, using the R64 symmetry reduction and independent incidence and prescribed-degree counts. Five structurally empty profiles: (2,2,2,4,4), (2,2,3,4,4,4), (2,3,3,3,4,4), (3,3,3,3,3,4), (3,3,3,3,4,4,4). Four nonempty profiles: (2,2,3,3,4), (2,3,4,4,4,4), (2,4,4,4,4,4,4), (3,3,4,4,4,4,4). All 59,303 configurations colorable, 4,849 verified representative five-colorings, 291,540 independently counted ordered incidences, 156,695,940 weighted fixed-component labeled instances; one bounded search failure resolved by both exact fallbacks. These counts are not counts of distinct graphs on all labeled vertices. Coverage conditional on Vizing upper-bound and adjacency premises, not Lean-certified end-to-end.

Balanced star quota theorem: take a balanced proper k-coloring of the critical deletion H=G-xy (existence follows from balancing by alternating paths). Let F=G-x, R the least Hall obstruction, P its r-1 nonzero exposure slots, Q=N_G(x)\\R, q=k-d_G(x)+1. There are q unused zero-exposure colors, |Q| used zero-exposure colors, and r-1 used nonzero-exposure colors. Write |E(H)|=ka+b, 0<=b<k. Each exterior matching M has |M|+epsilon in {a,a+1}, where epsilon=1 for used colors and zero otherwise. Its large-class indicator is ell=|M|+epsilon-a; exactly b indicators equal one. For a used zero-exposure color the outside neighbor assigned that color must be exposed by M; assign its singleton bit v in Q. The other slots have v=0. For any exterior cut C the actual matching partition gives a choice of triples (|M intersect C|,ell,v) whose first two coordinates sum to (|C|,b) and whose third coordinates partition Q. Therefore the exact coupled sumset test is necessary for criticality. Domain generation preserves prescribed exposure within R and saturation of mandatory exterior vertices; it is a relaxation (does not require edge-disjointness between selected domains, nor consistent selections across cuts). The actual exterior coloring is a witness for each quota row. R65 tests all subsets of R and all exterior singleton cuts, with independent backward recursion compared to forward reachability on every row. R64 joint packing remains a separate necessary test; their witnesses need not coincide. 2,400 deterministic sampled abstract controls (978 separate-coordinate feasible, 676 coupled feasible, 302 strict); 234 graph controls as R64, 574 orientations, 349 prior surviving sets, 308 new survivors (8 empty domains, 33 infeasible quota rows), 368 -> 348 orientations, 13 -> 12 whole graphs, 12/12 critical graphs preserved. 164/164 actual Hall witnesses, 72/72 critical deletion controls, 1,620 actual quota rows and 2,969 graph-only quota rows. The actual witnesses are minimum mass; no new nonminimum critical witness is claimed. The integrated R65 stage reran locally and passed including independent coverage reconciliation; all earlier stages preserved rather than rerun following R64 success. No Lean promotion.

## R66 — balanced linked exterior partitions

R65 supplied log confirms cumulative Python PASS and candidate 2/8. Selected three additional complete order-thirteen quintic profiles: (2,2,4,4,4), (2,3,3,3,3), (3,3,3,4,4,4). Reuse the R65 exact low-component and full stabilizer orbit enumeration, independent ordered incidence and major degree counts, verified colorings, and exact fallback (19 bounded failures). All 532,818 configurations covered by 25,075 representative colorings; 988,260 ordered incidences, 2,724,217,230 weighted fixed-component labeled instances. The 12 disjoint completed profiles now comprise 592,121 configurations, 29,924 representative colorings, 1,279,800 ordered incidences, and 2,880,913,170 weighted fixed-component labeled instances. Conditional on Vizing upper and adjacency premises; counts are not counts of all distinctly labeled graphs. 17 profiles remain.

Exact balanced partition theorem: retain notation of R65. For every slot i choose one matching M_i with prescribed exposure on R, mandatory vertex saturation and size |M_i|+epsilon_i=a+ell_i, ell_i in {0,1}. For the outside used zero-exposure slots choose a singleton v_i in Q exposed by M_i; other v_i are empty. Require the M_i to partition E(F), sum ell_i=b and the v_i to partition Q. Require every exposed/free pair to be internally linked on the prescribed exposure hyperedge. A balanced critical deletion coloring supplies simultaneous witnesses to every condition: its exterior classes partition E(F); the star colors supply the injection; balance supplies the quota; R58 escape argument supplies linkage. Conversely a solution is an actual balanced deletion coloring with that specified Hall pattern: use Hall minimality (every proper subset of R has enough available colors) to assign the r-1 Hall colors injectively to R minus any specified hole. The independent outside injection supplies remaining star colors; the palettes are disjoint. The linkage property is necessary, not sufficient for criticality: other recolorings or other deletion edges can rule out criticality. MRV search propagates disjointness, uncovered edges/ports, remaining large-class quota, and pairwise linkage. A separate fixed-slot recursion verifies every classification; component pairing is checked against the independent vertex traversal oracle, and successful solutions are checked for exact domains, union, disjointness, quotas and linkage. On the unchanged R65 graph sample, 308 -> 264 Hall sets, 348 -> 314 orientations, 12 -> 12 graphs, all 12 actual critical graphs preserved; 164 actual Hall obstructions and 72 critical deletions preserved. 1,000 deterministic abstract controls: 259 total-cardinality-quota feasible, 82 exact partition feasible (177 strict). 1,472 independent partition comparisons total, 2,752 independent linkage comparisons on graph-based queries. Actual sample witnesses are minimum mass; no new nonminimum critical witness claimed. Earlier cumulative stages preserved, new integrated stage executed locally. No new formal promotion.

## R67: single-swap closure of exact balanced exterior partitions

Let G be k-critical, xy an edge, H=G-xy and F=G-x. Restrict a balanced proper k-coloring of H to F. R66's exact partition condition is necessary. Strengthen it by requiring every exterior two-color component swap, including swaps involving two center-used colors, to leave the full star unassignable. A swap preserves proper coloring of F; if the resulting available lists on N_G(x) admit an SDR, assigning those colors to all star edges yields a proper coloring of G. Therefore every such swapped exterior coloring has a deficient Hall subset (which may differ from the original least obstruction). This condition does not require balanced intermediate colorings. The unchanged exterior must also be unassignable. This is necessary for every proper exterior coloring of a critical graph, not sufficient for criticality. In particular absence of an extension after one swap does not rule out longer sequences or other recoloring components.

The exact R67 solver enumerates R66-balanced linked partitions with an additional terminal predicate checking this closure. MRV and independent fixed-order recursion are cross-checked; edge-mask component traversal is independently compared with edge-intersection closure, star SDR dynamic programming with exhaustive Hall subsets, and each found extension is checked as a full proper coloring of G. On the identical R66 graph collection 264 -> 250 Hall sets and 314 -> 298 oriented edges; 12/12 critical graph controls preserved; no new whole-graph exclusions. 724 graph terminal checks, 280 closed and 444 verified extensions. On 164 actual Hall controls, 154 remain closed and 10 are resolved, all 144 actual critical orientations preserved. These are sampled graph controls, not an exhaustive general classification.

Independent quintic enumeration: full order-thirteen profiles (2,2,2,3) and (2,3,3,4,4), 1,024,380 and 729,146 configurations, 4,040 and 85,486 representative proper five-colorings; four exact fallbacks. Weighted fixed-component labeled instances 14,100,508,800; 456,120 ordered incidence arrangements. Cumulative R65-R67 14/29 profiles, five structurally impossible, 2,345,647 configurations, 119,450 representative colorings, 16,981,421,970 weighted fixed-component labeled instances. Conditional on standard Vizing premises; no Lean promotion. R67 is post-reset Python candidate 4/8; 219 certified audits and full gate preserved.

## R68 — bounded exterior Kempe reachability modulo palette permutations

For G k-critical, F=G-x and any proper k-coloring of F, every proper coloring obtainable by a finite sequence of two-color component swaps must remain star-unassignable. Otherwise an injective choice of missing colors on N_G(x) yields a verified k-edge-coloring of G. The deficient Hall set may change at each step, and the intermediate colorings need not be balanced. In particular a balanced linked deletion partition must have an entire radius-three ball with no extendable state. This is a necessary condition, not a characterization of criticality. A global permutation of the palette is an automorphism of the Kempe-state graph preserving full-star SDR feasibility: permute the two selected colors and the same edge component is swapped. Therefore quotienting by global palette permutations preserves minimum distance to the invariant target set. Sorting the tuple of matching edge masks gives a canonical orbit key, even when some classes are empty. Each quotient edge lifts to a corresponding swap of any representative by conjugating the selected colors. Breadth-first search enumerates the radius-three quotient ball; intermediate states need not obey the starting balanced quotas. A search that reaches its radius limit is not asserted to exhaust its full component. Count an exhausted component only if the next frontier is empty before that limit. All reached states and swaps are checked for proper coloring, every star SDR is checked against exhaustive Hall subsets, and every extension is verified directly on G. An independent labeled edge-color BFS with exhaustive permutation SDR checking verifies both classification and minimum distance on 1,039 controls (770 direct, 182 distance one, 13 distance two, 74 obstructed within radius three). The labeled oracle is restricted to a deterministic sample of small graphs (exhaustive through four vertices, sampled orders five and six, palette at most four, centers with at least two neighbors).

Exact R68 graph partition screening uses R67 as a prefilter, then applies the new predicate to all relevant R66-balanced linked partitions via the MRV and independent fixed-order recursion. The same R67 control collection (234 graphs, 574 orientations) yields 250 -> 228 Hall sets, 298 -> 274 orientations, 12 -> 12 graphs; all 12 critical graphs preserved. 250 exact partition comparisons, 706 graph terminal radius queries, 7,754 canonical states tested, 69,460 verified swaps, 46,684 independent component comparisons; 448 extension lifts (224 at distance one, 224 at distance two) and 258 closed terminal checks, of which 60 exhaust their quotient component before the radius limit. Repeated terminal checks across different candidate partitions are not distinct graphs. The terminal radius query can find a distance-one extension for a different partition even when a single-swap-closed partition exists for that Hall set. On the 154 actual Hall controls surviving R67, 144 remain closed and ten admit distance-two extension; all 144 true critical orientations preserved, with 76 fully exhausted components before the radius limit. 707 actual state tests, 3,106 swaps and 1,914 independent component comparisons. No distance-three-only extension arose in these controls. All 20 noncritical actual Hall controls are recovered across R67 and R68. No whole-graph exclusion beyond R67 on this sample. The radius-three necessary condition is general-order; no new Lean proof or general conjecture claim is made.

Independent quintic enumeration: complete order-thirteen profile (2,2,3,4), two low-component types, five sorted incidence configurations/orbits, 113,400 ordered incidences, 3,252,165 prescribed major-graph configurations, 102,375 verified representative proper five-colorings, 23 bounded failures recovered by exact fallback, 69,885,244,800 fixed-component labeled instances. Cumulative 15/29 profiles (five structurally impossible), 5,597,812 configurations, 221,825 verified representative colorings, 1,849,320 ordered incidences, 86,866,666,770 weighted fixed-component labeled instances. These weighted counts are not counts of distinct graphs on all labeled vertices. Conditional on Vizing upper and adjacency premises; 14 order-thirteen profiles remain. R68 is candidate 5/8 after the full-gate reset, retains 219 certified audits and the unchanged full verification gate.

## R69 — capacitated Hall theorem for independent palette-block permutations

Let F=G-x and let L(v) be the missing palette at each star neighbor. Partition the palette into blocks B. The spanning subgraph F_B of edges whose colors lie in B includes isolated vertices as singleton components. Permuting B independently within each component preserves proper coloring, since edges of B incident at a vertex all lie in the same component and distinct blocks have disjoint colors. For a star-neighbor subset S define h_B(S)=sum over components C of |union_{v in S intersect C}(L(v) intersect B)|. A full-star extension under this family of permutations exists iff for every S, |S| <= sum_B min(|B|,h_B(S)). Proof: a network has source-to-star-vertex arcs of capacity one, arcs from each star vertex to its available local (B,C,color) slots of capacity greater than |N(x)|, local slot-to-block arcs of capacity one, and block-to-sink arcs of capacity |B|. A finite minimum cut may be chosen with no high-capacity arc crossing (the source-only cut costs |N(x)|). Fix the source-side star subset S. Adjacent local slots must be on the source side; the optimum downstream cut for each block costs min(|B|,h_B(S)), with remaining source arcs costing |N(x)|-|S|. Integral max flow is therefore equivalent to the inequality. A unit assignment selects distinct original colors within each component, and no more than |B| vertices globally per block. Give those vertices distinct target colors in B; the local selected-to-target maps are partial injections and extend to permutations of B independently in each component. This gives a proper full coloring. Conversely every extension by block permutations gives such an assignment by taking inverse images of the selected target colors. Criticality requires a deficient subset for every palette partition. This is an exact criterion for this move family, not for arbitrary Kempe reachability or criticality itself.

Implementation independently checks a disjoint-subset DP (local SDR and block quotas), direct global star injections with independent union-find and local permutation enumeration, and every capacitated Hall subset inequality. A successful DP yields explicit component permutations and a verified full coloring. On deterministic sampled controls (exhaustive orders 3–4, sampled 5–7, k<=5), 1,493 star queries, 27,293 palette partitions, 288,215 cut rows (12,226 deficient), 1,045 direct extensions, 358 nontrivial recovered queries and 90 blocked. Of the recovered queries, 345 are at radius one and 13 at radius two; no new beyond R68's radius-three bound. 13 actual critical graphs (atlas through order six and three subcubic boundary patterns), 192 deletion orientations, 1,188 palette partitions and 10,404 cut rows (1,502 deficient); every orientation remains blocked. The graph-only R68 Hall partition screening is unchanged. A missing import in the first local critical run was repaired before fresh verification; no previous source file changed apart from documentation and cumulative Python dispatcher.

Independent quintic partial cover: target (2,3,3,3), low graph empty, selected sorted major incidence seeds (0,0,1,1,2,6,10,12,12) and (0,1,1,2,4,6,8,10,12), including their entire low-label automorphism orbits. Two of six incidence orbits, four of 19 sorted incidence configurations, 317,520 ordered arrangements; 1,296,801 prescribed major configurations, 57,143 verified representative colorings and nine exact fallbacks, 119,636,364,960 weighted fixed-component labeled instances. Full profile total 9,503,316 configurations; 8,206,515 remain. Cumulative 15/29 completed profiles plus partial target; 6,894,613 configurations, 278,968 colorings and 206,503,031,730 weighted instances, conditional on Vizing premises. Partial coverage is not counted as a completed profile. R69 candidate 6/8 after reset; 219 certified declarations and ordinary full verification gate preserved.

## R70 — simultaneous disjoint palette deficit repair

Fix a proper exterior coloring, let U(S) be the union of missing colors at S, and let d(S)=|S|-|U(S)|. For a nonempty palette block B, define g_B(S)=min(|B|,h_B(S))-|U(S) intersect B| with h_B as in R69. The local slot count h_B is at least the cardinality of the union U(S) intersect B; also |B| bounds that union. Thus every gain is nonnegative. For any partition P, disjointness gives sum_B |U(S) intersect B|=|U(S)|, so R69 is exactly sum_{B in P} g_B(S)>=d(S) for all S with d(S)>0; other rows are automatic. In a critical edge deletion coloring, the original star except its deleted edge already has an injection. Hence the maximum Hall deficit is exactly one (at least one by noncolorability, at most one by the existing partial assignment). Every deficient row then has unit demand. A block covers a deficient row iff its gain is positive. A full extension exists iff pairwise disjoint nonempty palette blocks cover every deficient row, because unused colors can be inserted as singleton blocks with zero gain. This is an exact equivalent formulation of R69, not an additional restriction beyond its full partition search. For general exterior colorings, use integer demands, requiring cumulative gains at least d(S) in every row. A canonical partition recursion selects the block containing the least remaining color, then subtracts its gains from the residual demands (truncated at zero). Memoization by remaining palette and residual vector is exact; early return fills remaining colors by singletons. Restricting maximum block size to two yields a matching-cover subproblem on palette colors. Independent row optimization uses the same least-color decomposition with additive scalar weights but cannot guarantee simultaneous coverage.

Deterministic controls (exhaustive order 3–4, sampled 5–7, palette at most 5): 1,442 star queries (990 direct, 452 obstructed), 927 deficient rows; 28,056 partition comparisons and 319,168 cut rows against the original R69 implementation. 349 obstructed starting colorings explicitly extended, all also by blocks of size at most two. 352 satisfy the independent per-row optimization relaxation, including three not jointly repairable. On 13 genuine critical graphs (atlas through order six and three boundary cores), 192 deletion orientations, 235 deficient rows, 1,188 partition comparisons and 10,404 cut rows; all 192 remain unextendable. Seven of these orientations have each deficient row individually repairable, but no simultaneous repair. Independent exhaustive partition oracle on 1,500 abstract integer-gain instances: 599 jointly feasible, 781 individually feasible, 182 strict relaxation false positives. Abstract gain tables are not asserted to arise from graphs. Explicit successful partitions lift through R69 and verify full colorings. All prior graph-only screening remains unchanged.

Independent quintic partial cover: additional sorted incidence seed (0,1,1,2,2,2,12,12,12) with empty low graph and entire low-label orbit, disjoint from R69 seeds. Three additional sorted incidence configurations, 15,120 ordered arrangements, 1,340,685 prescribed major configurations, 6,986 representative five-colorings, two exact fallbacks, 6,757,052,400 fixed-component labeled instances. Cumulative partial target 2,637,486/9,503,316 configurations, seven of 19 sorted incidence configurations and three of six incidence orbits; 6,865,830 configurations remain. Cumulative order thirteen 15/29 complete profiles plus partial target, 8,235,298 configurations, 285,954 colorings and 213,260,084,130 weighted fixed-component labeled instances. Conditional on Vizing premises, not Lean-certified. R70 is candidate 7/8 after reset. All previous gates and 219 audited declarations retained; R71 scheduled consolidation.

## R71 — capped Pareto repair certificates and seventh-batch consolidation

R70 passed the supplied cumulative Python-only gate (candidate 7/8); R71 is the scheduled full consolidation boundary, not an additional Python-only batch slot. Reconstructed the baseline by overlaying all 70 Google Drive revisions in ascending order. All previously successful files remain byte-identical except the root import, additive audit declarations, mandatory Python dispatcher and documentation. The ordinary full verifier is unchanged.

For a fixed R70 gain table with demands d_j>0, define C(v)_j=min(d_j,v_j). For a remaining palette mask M let F(M) be the componentwise maximal capped gain vectors attainable by partitions of M. F(empty) contains only the zero vector. For nonempty M choose its least color i; enumerate every block B contained in M with i in B. Then F(M) is exactly the maximal vectors among C(g_B+v) for v in F(M\\B). Proof: the unique block containing i determines a disjoint partition of the rest; C(C(a)+b)=C(a+b) for nonnegative coordinates; dominance is preserved by adding g_B and capping. Every discarded vector is dominated by a retained realizable vector (finite set), hence its continuations cannot improve feasibility. The recurrence preserves feasibility on every projection of the row set, not merely the original conjunction. The full repair is possible iff d itself belongs to the frontier. For any row subset J, the maximum of sum_{j in J} v_j over the frontier is an exact integer upper bound on capped repair; it equals sum_{j in J} d_j iff the projected conjunction is feasible. Thus an infeasible projection has a strict, directly checkable integer obstruction. Deleting rows whenever the projection remains infeasible yields an inclusion-minimal core: after deletion, any previous successful proper-subset test remains successful by monotonicity. For each retained row, deleting it must admit some partition. This proves minimality under inclusion, not minimum cardinality. The simpler additive upper bound max_P sum_{B in P} sum_{j in J} min(d_j,g_Bj) may double-count the same row across blocks; a strict additive bound is sound but the capped-total bound can be stronger. All arguments refer to a fixed exterior coloring and the R69/R70 partition move family, not arbitrary recoloring or full criticality.

Exact results: 1,442 graph-star queries (990 direct, 349 repaired, 103 obstructed), 927 deficient rows, 9,567 partition vectors checked on deficient cases. Of the 103 failures, 100 inclusion-minimal cores are single rows and three are pairs; 59 cores strictly shrink the original deficient-row set. Thirteen critical graphs give 192 deletion orientations, 235 deficient rows and 1,188 partition comparisons; 185 one-row cores and seven two-row cores, 36 strictly smaller than their original row sets, all 192 blocked. No additional criticality exclusion is claimed. Abstract controls: 1,500 deterministic gain tables, 599 feasible, 901 infeasible, 83,100 exhaustive partition comparisons; 698 singleton cores, 138 pairs, 48 triples, 15 quadruples, two quintuple cores. 89 failures have strict capped-projection bounds where the selected core's additive bound is inconclusive. These are abstract gain tables, not claims of graph realizability. 11,906 independent scalar arithmetic rows (gain, residual/cap, dominance and weighting); 93,855 total independent partition comparisons. Independent full enumeration checks the exact maximal vector sets, the R70 recursion checks full feasibility, and direct enumeration checks every minimal-core deletion and projected bound. The cumulative dispatcher compares against a fixed exact ledger and preserves every prior stage; the R71 verifier stage was executed twice locally. Neither prior ledger equality nor Python checks imply Lean certification.

Lean module BatchSeven consolidates R64--R70 with 24 new named audit targets: joint class disjointness, palette budget, balanced slot and total counts, cut quota, disjoint star injection, partition size, component reach composition and continuation, independent region-permutation properness, block capacity and gain identity, summed gain and deficit equivalence, preservation of nondeficient rows, one-hole unit demand, positive block existence, residual step, projection monotonicity, weighted demand and obstruction, capped pair, accumulation and dominance. These are actual proof candidates using the existing BatchSix graph model; all combinatorial domain/existence premises remain explicit. The full max-flow Hall theorem, existence of balanced deletion colorings, incidence-catalog coverage, and all graph-to-domain realization statements are not formalized end-to-end. 243 named declarations scheduled for axiom audit, 219 previously certified. The unchanged full gate was actually invoked here and rejected before compilation because `lake` is not installed in the container. No access to the Windows worker from this runtime and no local network installation was performed. Full compilation, axiom audits, and complete historical Python rerun remain pending on the configured host. No new finite-order coverage or certified bound promotion. Quintic partial target remains 2,637,486/9,503,316; overall order-thirteen coverage remains 15/29 complete profiles, 8,235,298 configurations, 285,954 representative colorings, conditional on the Vizing premises.

## R72 — seventh-batch finite-sum elaboration repair (full gate still due)

The supplied R71 log reports successful cumulative Python verification, followed by a local Lean build failure in `BatchSeven.lean` at lines 35, 111 and 121. The reported unbound `i` / mismatched argument errors are caused by the scope of unparenthesized additive and subtractive summands. R72 specifies `Fin k`/`Fin p` binders and encloses each compound summand and complete sum explicitly, repairing `exterior_balanced_total`, `palette_partition_gain_identity`, and `palette_deficit_repair_iff` without weakening any hypothesis or conclusion. No axiom, sorry, admission, or audit deletion is introduced. The unchanged full gate and all 243 audit targets remain mandatory; 219 remain the previously certified baseline. The cumulative Python dispatcher adds 5,992 finite balance checks, 3,616 finite gain identities, and 39,088 deficit equivalences (48,696 checks total, including zero-length vectors). The focused R72 stage and complete R71 Pareto stage reproduced their expected results locally; full historical Python verification passed on the R71 host, not rerun locally in its entirety. The full gate was invoked locally and stopped at missing Lake, so R72's Lean compilation is unverified. No new coverage or promotion; no batch reset. The next configured verification must be full Lean verification, rather than a new Python-only mathematical batch.

## R73 — exact minimal-transversal palette obstruction certificates (eighth batch 1/8)

The supplied R72 full configured host gate passed: Lean 4.37.0-rc1, 2001 build jobs, all 243 named axiom audits, cumulative Python verification, exit code zero and explicit batch reset. Promote the audited declaration baseline from 219 to 243 (not a proof of the unrestricted conjecture or a formalization of the finite enumeration). All Lean files and verify_build.py remain byte-identical. R73 starts the next Python-only batch at 1/8.

For a fixed palette gain table with positive demands d, let E(P) be the set of rows whose total gain under partition P is less than their demand. A row subset J is infeasible precisely when J intersects E(P) for every partition P. Thus the inclusion-minimal infeasible row sets are precisely the minimal transversals of the failure hypergraph. A Pareto-dominating capped vector has a subset of the failure rows of a dominated vector; deleting supersets of failure edges does not alter the hitting-set family. Starting with the antichain {empty set}, process each minimal failure edge E: retain each partial transversal T intersecting E, otherwise replace T by all T union {j} for j in E, then delete duplicate and strictly containing sets. Induction: every transversal of the processed edges contains an old minimal transversal; if that old transversal does not meet E, add an element of its intersection with E from the new transversal. Conversely each generated candidate hits all processed edges. Therefore the resulting antichain contains exactly all minimal transversals. Empty failure edge means a fully feasible partition and no transversals; empty edge family has the unique empty transversal. The double-transversal identity follows because a set contains an edge of an inclusion-minimal edge family iff it meets every minimal transversal (if it contains no edge, its complement hits every edge). A minimum-size transversal is a cardinality-minimal obstruction, unlike the R71 greedy inclusion-minimal core. Each deletion has an explicit raw partition witness; the intersection of minimum cores identifies their common rows, not necessarily rows in every inclusion-minimal core.

Exact results: 1,442 ordinary graph-star queries, 990 direct, 349 feasible repair, 103 obstructed; 170 inclusion-minimal cores, 126 minimum-cardinality cores, 38 failures with multiple cores and 27 with mixed sizes. All 192 critical orientations across 13 graphs remain blocked; 221 cores, all minimum-cardinality within their instance, 29 orientations have multiple cores, seven orientations require two rows. On 1,500 abstract gain tables, 901 failures have 2,007 inclusion-minimal cores and 1,850 minimum-cardinality cores; 34 greedy R71 cores strictly exceed the minimum size. Abstract tables are not asserted graph-realizable. All 93,855 raw partition comparisons, 32,632 row-subset checks on deficient gain tables, 3,117 per-core deletion witnesses and 1,478 independent hypergraphs (30,922 further subset checks) passed. The hypergraph controls exhaust all families on up to three rows and sample 600 each on four and five rows. Every minimal core and its dual are cross-checked by exhaustive independent subset oracles. The new read-only dispatcher stage was run twice, including one integrated invocation with the R72 arithmetic stage. Full historical rerun not repeated here; R72 host already passed. No new finite graph coverage: 15/29 completed quintic order-thirteen profiles, partial (2,3,3,3) 2,637,486/9,503,316, cumulative 8,235,298 configurations and 285,954 representative colorings, conditional on Vizing premises. New transversal statements are mathematical arguments and Python checks pending later Lean formalization; no new certified theorem promotion.


## R74 — further quintic order-thirteen coverage and independent Burnside certificate

The R73 supplied host log confirms all cumulative Python checks, including exact transversal certificates and 192 preserved critical orientations; the 243-declaration R72 Lean-certified baseline remains unchanged. The eight-checkpoint schedule is advisory, not mandatory. This revision requests Python explicitly because it extends finite computational coverage without modifying any Lean declaration; the full verification gate and all audit requirements remain unchanged.

The fourth incidence orbit in profile (2,3,3,3) has canonical sorted mask seed (1,1,2,2,2,4,8,12,12). Its three distinct incidence masks each have 697,410 major-graph completions, by independent last-vertex degree recursion. The 48-element stabilizer acts on the nine major vertices; exact orbit traversal verifies all 15,868 representative five-edge-colorings with no negative fallback, covering 2,092,230 configurations and 31,634,517,600 fixed-degree-block labeled configurations. Disjointness from R69/R70 is checked by low-vertex permutations; every representative satisfies the degree and Vizing adjacency conditions. The new independent Burnside certificate counts fixed major graphs for each stabilizer permutation, by decomposing unordered major-vertex pairs into cycles, then counting unions of entire cycles with exactly the prescribed vertex degrees using residual-degree recursion. For identity use the independent degree recursion. Sum of fixed counts is 761,664; dividing by 48 yields exactly 15,868, agreeing with orbit traversal. Stabilizer closure, edge-cycle closure, exact divisibility, and all coverage arithmetic are mandatory checks. No new dependence or theorem promotion. No formalization of the full catalog or Vizing premises is asserted.

Cumulative profile coverage is 4,729,716/9,503,316 configurations (10/19 incidence masks, four of six orbits), 15/29 fully completed profiles, 10,327,528 cumulative configurations, 301,822 representative colorings, and 244,894,601,730 fixed-degree-block labeled configurations. Two incidence orbits remain in this profile. The R74 stage passed locally; the historical suite has passed in the supplied R73 log and remains mandatory on the host. `results/R74.json` is a comparison ledger, not a substitute for rerunning the exact checker. No new Lean claim; unrestricted conjecture remains open.

## R75 — closure of the quintic (2,3,3,3) profile with independent orbit counts

R74 supplied cumulative Python verification passed (including 761,664/48 Burnside orbit count). R75 completes the two remaining incidence orbits, with sorted seeds (0,1,1,2,2,4,10,12,12) and (1,1,2,2,4,4,8,10,12). Their low-label orbits contain respectively six and three distinct sorted masks, with 446,895 and 697,410 independent major-graph completions per mask. The old four incidence orbits and these two are explicitly pairwise disjoint, and their union is checked equal to the entire admissible catalog. No other nonempty low graph contributes an admissible incidence. The separate multiplicity and last-vertex degree count yields 2,681,370 and 2,092,230 configurations; 272,160 and 136,080 ordered incidence assignments; 121,626,943,200 and 94,903,552,800 fixed-degree-block labeled configurations. The sum of all six incidence orbits is 9,503,316 configurations, 19 sorted masks and 786,240 ordered assignments. The independent R74 edge-cycle residual-degree Burnside count is reused for each new seed (stabilizers of sizes 8 and 16, fixed-graph sums 466,968 and 726,384); it agrees with the enumerated 58,371 and 45,399 major graph orbits. All 103,770 representative five-edge-colorings were verified, one via exact fallback. The prior R74 enumeration is parameterized with identical defaults so the new checker can reuse the same implementation without bypassing any earlier gate. Results are independently rerun and compared to the exact JSON ledger, not accepted from the ledger alone. The previously partial profile is now complete, increasing completed profiles to 16/29, cumulative configurations to 15,101,128, representative colorings to 405,592 and fixed-degree-block labeled configurations to 461,425,097,730. Conditional on the existing Vizing adjacency premises. No additional Lean source or audit changes; no certified promotion. Python checkpoint chosen for finite computational advancement, not the advisory revision count. Full formal gate remains mandatory according to dashboard safeguards. The unrestricted conjecture remains open.

## R76 — partial coverage of quintic profile (2,4,4,4,4), nonempty low graphs

The supplied R75 log ends in successful cumulative Python verification; the R75 completed profile and its coverage ledger are preserved. For R76 the degree profile has five low and eight major vertices. Independently enumerate all labeled low graphs satisfying the existing low-graph conditions (41), and compare their component signatures against the seven-type catalog. For every low graph type, independently count all ordered incidence assignments by the recurrence on remaining column count and residual row degrees, and count major-graph completions by exact last-vertex degree recursion. Sum over sorted incidence masks, weighting by 8! divided by the product of mask multiplicity factorials. These checks cover the entire profile catalog, including the four types not yet tested for colorability. The three selected types are edgeless, one edge and a two-edge path. The R74 shared orbit enumerator now takes optional profile and low-component selection parameters; previous defaults are unchanged. For each fixed low graph L, the low-vertex action is its degree-preserving automorphism group. For each incidence mask multiset, take the stabilizing low permutations and all major-vertex bijections respecting the induced mask map. This yields the major-vertex stabilizer H. Burnside's lemma counts its orbits by summing invariant graphs (unions of cycles on unordered major pairs with prescribed degree vector). No change to the previous default empty-low-graph Burnside calculation. The 125 independent orbit counts agree with the 175,671 representatives. Explicit orbit traversal checks disjointness, degree and Vizing adjacency, and proper five-edge-colorings, including 34 exact fallback checks. The three strata cover respectively 82,506, 438,112 and 896,923 configurations (1,077, 34,734 and 139,860 representative colorings), 263 sorted masks and 3,034,080 ordered assignments. All 1,417,541 are colorable. The remaining strata are triangle, two disjoint edges, three-edge path, and four-cycle; 4,320,673 configurations remain for this profile. Total coverage 16,518,669 configurations and 581,263 representative colorings, 477,614,358,930 fixed-degree-block labeled configurations, 16/29 full profiles. The earlier R75 completed profile is retained separately in the ledger to avoid double counting. R74 regression reproduces the existing result; R76 compares the exact independently regenerated ledger. The full historical Python suite was not rerun locally; it passed on the supplied R75 host. No Lean source or full-gate changes, no promotion beyond 243 previous audits. Python verification selected because this is finite coverage, conditional on existing Vizing premises. Unrestricted conjecture remains unresolved.

## R77 — closure of quintic profile (2,4,4,4,4)

Both supplied R76 logs end in successful cumulative Python verification; the second includes the verification-cache report (zero hits/reuses for that run). R77 regenerates the complete low graph catalog independently, including the 41 labeled admissible low graphs, and requires exact agreement with the R76 seven-type catalog. The four remaining canonical low graphs have respectively 111, 221, 168 and 117 sorted incidence masks; their exact independent prescribed-degree counts give 858,966, 1,372,210, 1,239,135 and 850,362 configurations. Their degree-preserving low automorphism actions split the incidence masks into 32, 46, 96 and 30 orbits. For each incidence orbit the R74/R76 stabilizer edge-cycle recurrence independently counts fixed graphs, then divides the fixed sum by the group order. The resulting 44,335, 59,655, 196,561 and 36,235 major graph representatives agree with the explicit enumeration, all receiving checked five-edge-colorings (8, 2, 1 and 0 exact fallbacks). The 204 new Burnside calculations and 336,786 new colorings cover 4,320,673 configurations; all seven types together cover 5,738,214, 880 sorted incidence masks, 10,570,700 ordered assignments and 67,375,227,920 fixed-degree-block labeled configurations. The disjoint union with the three R76 strata is checked against the whole admissible catalog; the completion flag and 17/29 completed profile count are derived rather than assumed. The R75 completed profile remains independently recorded. Cumulative order-thirteen coverage 20,839,342 configurations, 918,049 representative colorings, 528,800,325,650 fixed-degree-block labeled configurations. These computations are conditional on existing Vizing premises. The new read-only R77 mandatory verifier compares the regenerated exact ledger; optional parallel replay uses separate workers for the four disjoint strata and preserves deterministic output ordering, while normal verification remains sequential. All previous checker implementations, historical ledgers, Lean sources, full gate and 243 previous audit declarations remain unchanged. No new formal promotion. Python verification chosen for computational closure, not the advisory count. The unrestricted conjecture is still unresolved.

## R78 — closure of quintic profile (3,3,3,3,4)

Both supplied R77 logs confirm the cumulative Python gate and fifth exploratory checkpoint. The order-thirteen degree profile has five low and eight major vertices. Under the existing adjacency premises the low graph is either empty or consists of a single edge joining degree three and degree four. An independent exhaustive low-graph oracle finds five labeled admissible low graphs, with exactly two signatures matching the catalog. The new checker independently reconstructs the set of 17 already completed profiles and checks disjointness against all 29 required profiles. For each low type it compares the ordered incidence recurrence to the sum of mask multiplicities, and uses the independent degree recursion to count major graph completions. The empty type has 72 masks, 745,920 ordered assignments, 1,393,560 configurations and 14,437,281,600 fixed-degree-block labeled configurations. The single-edge type has 400 masks, 6,765,360 ordered assignments, 6,004,160 configurations and 101,951,572,800 fixed-degree-block labeled configurations. Their incidence orbit counts are 7 and 82, respectively. Every independent edge-cycle Burnside count agrees with the explicit orbit traversal. The 16,042 and 436,118 orbit representatives receive checked proper five-edge-colorings; 12 bounded attempts require exact fallback, all in the second stratum. Both strata are disjoint, exhaust the catalog, and cover 7,397,720 configurations. Cumulative 18/29 complete profiles, 28,237,062 configurations, 1,370,209 representative colorings, 645,189,180,050 fixed-degree-block labeled configurations. No other profile is promoted. The new R78 exact ledger is a comparison target only; mandatory replay regenerates it without writing files. The full historical Python suite was not repeated locally; the preceding R77 suite passed on the configured host. All earlier checker modules and certificates remain unchanged, with only the cumulative dispatcher extended; all Lean modules, full verification gate and 243 prior audited declarations are preserved. Another Python checkpoint is selected because this advance is finite coverage under the existing Vizing premises. No new Lean certification and no unrestricted proof.

## R79 — six-low-vertex quintic order-thirteen coverage

The supplied R78 log confirms the cumulative Python gate and sixth exploratory checkpoint. The new profile (3,4,4,4,4,4) is independently verified to be outside the completed set of 18 and within the required 29. The low graph oracle enumerates 458 labeled admissible low graphs and matches all 18 signatures. For each low type, independent ordered incidence recursion agrees with the sum of sorted-mask multiplicities; prescribed-degree recursion counts each major graph completion. Five types have no feasible incidence assignments, leaving 13 positive types, 31,013 masks and 13,867,046 configurations. The six selected positive strata have low edge sets ((0,1),(4,5)), ((3,4),(3,5),(4,5)), ((2,3),(3,4),(4,5)), ((1,2),(3,4),(4,5)), ((2,3),(2,5),(3,4),(4,5)), ((0,1),(3,4),(4,5)). Their counts are 87,400, 176,934, 277,085, 417,790, 885,174 and 900,187. Their orbit representatives number 13,395, 9,547, 82,918, 70,118, 75,404 and 328,390. The independent stabilizer edge-cycle fixed-point recurrence agrees with explicit orbit traversal in 1,929 incidence orbits. All 579,772 representatives received a checked proper five-edge-coloring, with 318 exact fallbacks. The disjoint six-stratum cover contains 5,498 sorted incidence masks, 17,787,000 ordered incidence assignments, 2,744,570 configurations and 8,806,116,060 fixed-degree-block labeled configurations. Seven positive strata remain, containing 11,122,476 configurations. No new completed profile is claimed. Cumulative 30,981,632 configurations, 1,949,981 representative colorings, 653,995,296,110 fixed-degree-block labeled configurations and 18/29 complete profiles, conditional on existing Vizing premises. R79 adds a mandatory exact read-only ledger replay with optional parallel workers, retaining the preceding verification stages. All previous Lean files and the ordinary full gate are unchanged, preserving 243 previously audited declarations. This is a Python-only checkpoint chosen for finite coverage, not a new Lean certification. The unrestricted conjecture remains unresolved.


## R80 — three further quintic order-thirteen low-graph strata

Both supplied R79 logs passed the cumulative Python gate (candidate seven). The exact R80 checker regenerates the independent R79 catalog of 458 labeled low graphs and 18 structural types (13 feasible), checks all seven cumulative count fields against the R78 baseline and R79 stratum rows, and requires the three new strata to be feasible and disjoint from R79. Their canonical low edge sets are ((1,2),(3,4),(3,5),(4,5)), ((1,2),(2,3),(3,4),(4,5)), and ((0,1),(2,3),(4,5)): respectively a disjoint edge and triangle, a five-vertex path, and three disjoint edges. The independent incidence and prescribed-degree recurrences yield 1,272,228, 1,272,228 and 1,355,520 configurations, with 83,060, 443,344 and 133,459 explicit representative five-edge-colorings. The 297, 1,285 and 428 independent Burnside counts agree with orbit traversal. In all, 3,899,976 configurations, 659,863 verified colorings (36 exact fallbacks), 2,010 Burnside counts, 7,927 sorted incidence masks, 28,364,280 ordered incidence assignments and 13,861,637,160 fixed-degree-block labeled configurations are added. Coverage of (3,4,4,4,4,4) rises to 6,644,546/13,867,046 (nine of thirteen feasible strata); 7,222,500 configurations remain across four strata. Cumulative 34,881,608 configurations, 2,609,844 colorings, 667,856,933,270 fixed-degree-block labeled configurations and 18/29 complete profiles. R80 adds a mandatory read-only exact ledger replay, with optional parallel workers and default sequential execution. All earlier checker modules, Lean sources, 243 audited declarations and full gate remain unchanged. The explicit Python verification request is based on finite coverage rather than the advisory checkpoint count; no new formal promotion or unrestricted proof.


## R81 — closure of quintic profile (3,4,4,4,4,4)

The submitted log repeats R79 candidate seven; it does not establish an R80 host pass. The retained local R80 replay passed. R81 includes the unchanged R80 checker and ledger to permit an overlay on either R79 or R80. The independently reconstructed catalog agrees with R79, checks the disjoint nine previously covered strata and all seven cumulative count fields against R80, and exhausts the four remaining feasible types. Their canonical low graphs and exact (configuration, checked coloring, Burnside count) triples are: [[1, 2], [1, 5], [2, 3], [3, 4], [4, 5]]: (1,464,665, 107,801, 397); [[0, 1], [3, 4], [3, 5], [4, 5]]: (1,512,547, 202,412, 720); [[0, 1], [2, 3], [2, 5], [3, 4], [4, 5]]: (1,952,211, 202,404, 843); [[0, 1], [2, 3], [3, 4], [4, 5]]: (2,293,077, 887,458, 2,700). All representatives received proper five-edge-colorings, with 157 bounded-attempt failures recovered by exact fallback. New coverage: 7,222,500 configurations, 1,400,075 representative colorings, 4,660 independent Burnside counts, 17,588 sorted incidence masks, 66,719,940 ordered assignments, and 27,143,239,200 fixed-degree-block labeled configurations. All 13 feasible strata and 13,867,046 configurations of this profile are covered; the five infeasible types remain excluded by the exact catalog. Cumulative 42,104,108 configurations, 4,009,919 colorings, 695,000,172,470 fixed-degree-block labeled configurations, 19/29 complete profiles. All four stratum functions ran successfully in parallel; the actual assembly and dispatcher comparison were exercised using those independently computed rows, and duplicate-stratum and bad-ledger rejection controls passed. A second exhaustive rerun and the entire historical suite were not performed locally. The mandatory read-only R81 stage regenerates all four strata and compares the full ledger; its default is sequential. All prior checker modules and historical ledgers are unchanged, as are the Lean sources, 243 prior audits and ordinary full gate. Python-only requested for finite coverage, conditional on existing Vizing premises; no new formal promotion.


## R82 — complete orbit census and edgeless stratum of (3,3,4,4,4)

The newly submitted log is byte-for-byte identical to the preceding R79 log (candidate seven); no R80 or R81 dashboard pass is inferred. The archive is an overlay on R79, R80 or R81 and contains the unchanged R80 and R81 checker/ledger dependencies. The independent low-graph oracle enumerates 26 labeled low graphs and seven canonical strata, with 3,210 sorted incidence masks in total. The ordered incidence and major prescribed-degree recurrences give 36,583,088 configurations. For every stratum, a disjoint low-mask orbit partition and independent edge-cycle Burnside recurrence determine the number of full graph representatives, with weighted identity counts reproducing configuration, fixed-degree-block labeled and ordered assignment totals. The 1,343 Burnside histograms satisfy group-size, fixed-sum and identity-maximum checks; the full census counts 5,733,682 representatives. It is a count certificate only, not a coloring certificate. The edgeless stratum has 52 incidence masks, 13 incidence orbits, 425,682 configurations, 395,920 ordered assignments, 3,649,904,160 fixed-degree-block labeled configurations and 9,516 checked representative five-edge-colorings, including 1,910 exact fallbacks. All 13 Burnside counts agree with explicit orbit enumeration; the independent replay matches the saved row. The two larger single-edge coloring runs were stopped before completion because of computational cost; neither is credited as colorable. The remaining six strata contain 36,157,406 configurations and 5,724,166 orbit representatives. The mandatory new verifier regenerates the full census and the edgeless colorings, then compares the exact ledger. Parallel and sequential census outputs agree; missing census, duplicate and missing stratum, and incorrect cumulative ledger controls are rejected. Locally the complete new checker ran, and the actual dispatcher comparison was exercised using its computed output; the historical suite was not rerun. Cumulative 42,529,790 configurations, 4,019,435 representative colorings, 698,650,076,630 fixed-degree-block labeled configurations, 19/29 completed profiles. All prior Lean files, historical checkers, full gate and 243 previous audited declarations are preserved. Explicit Python verification requested for this computational advance under existing Vizing premises; no new Lean certification or unrestricted proof.

## R83 — matching decomposition search and incidence-block certificates

For a residual graph with maximum degree at most q, each prospective color
class is a matching saturating every vertex of degree q. Search for a
matching of size ceil(m/q), remove it, and recursively color the remaining
edges with q-1 colors. The chosen size is a heuristic restriction, not a
negative certificate. At q=2, alternate along paths and cycles and validate
the result; odd cycles fail. The search is bounded, and unsuccessful search
falls back to the legacy bounded solver and then exact edge coloring. All
successful outputs are checked with the independent edge-coloring verifier.
No new negative conclusion is inferred from a bounded search.

The triangle stratum of (3,3,4,4,4) has 92 incidence orbits, with 241,154
major-graph orbit representatives in the R82 census. R83 deterministically
selects the 40 lowest representative-count blocks (ties by canonical mask
seed). Regenerated independent fixed-point counts and explicit major orbit
partitions agree. The 159 sorted incidence masks in these disjoint blocks
cover 1,427,433 configurations, 28,572 representatives and 1,279,600 ordered
incidence assignments. All are colorable. R82's edgeless stratum is disjoint;
combined profile coverage is 1,853,115/36,583,088. The remaining triangle
blocks and five other strata are unresolved. On the first 16 representatives
of each selected block, the matching solver succeeds 640/640 versus 555/640
for the old bounded solver. This measures success rate, not elapsed-time
speedup. All 4,396 small graph/palette controls were checked, with 2,212
validated successful heuristic outputs; odd-cycle and zero-budget controls
reject. Full historical verification is unchanged and new ledger comparison
is mandatory. No new formal certification is asserted.

## R84 — complete triangle incidence stratum

The submitted log is again the R79 candidate-seven log, byte-identical to the previous submission. R84 preserves all R80–R83 dependencies for direct overlay on R79. The remaining 52 of 92 triangle incidence-orbit blocks of (3,3,4,4,4) are exhaustively checked by independent Burnside counts and explicit major-orbit enumeration. All 212,582 representative colorings are independently verified; 212,581 use matching extraction, one uses the legacy bounded solver, and none needs exact fallback. New coverage: 4,743,612 configurations, 411 sorted masks, 8,769,600 ordered assignments, 96,998,186,880 fixed-degree-block labeled configurations. Combined triangle coverage: 6,171,045 configurations, 241,154 representative colorings, 92 blocks. Combined weighted graph, labeled, ordered and mask totals agree with the R82 catalog. The R83 and R84 blocks are disjoint and exhaust the triangle partition. On 832 identical comparison graphs, matching extraction succeeds on 832 and the old heuristic on 743; this is a success-rate comparison, not a timing benchmark. The initial 30-block run matches the corresponding prefix of the complete 52-block run. The independent integrated R84 replay passes; missing and duplicate blocks, missing witnesses, altered Burnside counts and wrong graph totals are rejected. Cumulative 48,700,835 configurations, 4,260,589 verified colorings, 805,545,059,510 fixed-degree-block labeled configurations; 6,596,727/36,583,088 current profile configurations, two of seven strata complete, 19/29 completed profiles. All historical checks and 243 previously audited Lean declarations remain intact. No new Lean compilation or unrestricted proof; full historical suite not locally repeated. Explicit Python verification requested.

## R85 — complete single degree-four-edge incidence stratum

The submitted R79 log is byte-identical to the preceding submission; it provides no newer dashboard verification. R85 independently regenerates the incidence partition for low edge (3,4) in profile (3,3,4,4,4), rechecks all 96 Burnside certificates, enumerates every major orbit and verifies every representative coloring. All 331,090 witnesses are obtained using the R83 matching extraction algorithm, without legacy or exact fallback. The full stratum covers 3,365,464 configurations, 273 sorted masks, 4,162,480 ordered assignments and 50,410,631,040 fixed-degree-block labeled configurations. All weighted totals agree with the R82 catalog. On 1,536 identical comparison graphs, the matching solver succeeds on all 1,536, versus 1,256 for the legacy bounded solver; this measures success rates, not timing. The integrated R85 replay passes with four workers. Six negative controls reject missing or duplicate blocks, missing witnesses, altered Burnside counts, incorrect graph counts and incorrect labeled counts. Cumulative coverage is 52,066,299 configurations, 4,591,679 representative colorings, 855,955,690,550 fixed-degree-block labeled configurations and 148,196,360 ordered assignments. Current profile coverage is 9,962,191/36,583,088 (three of seven strata); 19/29 profiles complete, including five structural exclusions. No new Lean certification; all 243 previously audited declarations and the ordinary full gate remain unchanged. The full historical suite was not repeated locally. The archive includes byte-identical R80–R84 checker and ledger dependencies for direct R79 overlay and requests Python-only verification.

## R86 — complete single mixed-degree-edge incidence stratum

The submitted R79 log is byte-identical to the preceding submission; no newer dashboard verification is inferred. R86 independently regenerates the incidence partition for low edge (0,2) in profile (3,3,4,4,4), rechecks all 168 Burnside certificates, enumerates every major orbit and validates every representative coloring. Of 639,477 proper colorings, 639,476 use R83 matching extraction and one uses the legacy bounded solver; no exact fallback is required. The complete stratum covers 3,333,985 configurations, 300 sorted masks, 4,516,120 ordered assignments and 49,586,861,800 fixed-degree-block labeled configurations; all weighted totals agree with the R82 catalog. On 2,688 identical comparison graphs, matching extraction succeeds 2,688 times, versus 1,968 for the legacy heuristic (720 new-only successes); this is a success-rate comparison, not a timing benchmark. Six negative ledger controls reject missing or duplicate blocks, missing witnesses, altered Burnside counts, incorrect graph totals and incorrect labeled totals. Cumulative coverage is 55,400,284 configurations, 5,231,156 representative colorings, 905,542,552,350 fixed-degree-block labeled configurations and 152,712,480 ordered assignments. Current profile coverage is 13,296,176/36,583,088, four of seven strata complete; 19/29 profiles complete, with five structural exclusions tracked separately. All historical checks, ordinary full gate and 243 previously audited Lean declarations are unchanged. The full historical suite was not repeated locally; no new Lean certification or unrestricted proof is claimed. The archive includes unchanged R80–R85 dependencies for direct R79 overlay and requests Python-only verification.


## R87 — complete two-edge-path incidence stratum

The submitted log is byte-identical to R79; no newer dashboard verification is inferred. R87 independently regenerates the incidence partition for low edges (2,3),(3,4) of profile (3,3,4,4,4), rechecks 197 Burnside certificates, exhausts the major orbits and validates every representative coloring. Of 868,843 proper five-edge-colorings, 868,841 use R83 matching extraction and two use exact fallback; no legacy-only success is needed. The full stratum covers 7,634,618 configurations, 608 sorted masks, 10,921,680 ordered assignments and 135,058,210,560 fixed-degree-block labeled configurations. Weighted totals agree with the R82 catalog. On 3,152 identical comparison graphs, matching extraction succeeds on 3,152, versus 2,670 for the previous bounded solver; 482 new-only successes. This measures success rates, not elapsed-time speedup. Six negative ledger controls reject missing and duplicate blocks, missing witnesses, altered Burnside counts, incorrect graph counts and incorrect labeled counts. Cumulative coverage is 63,034,902 configurations, 6,099,999 representative colorings, 1,040,600,762,910 fixed-degree-block labeled configurations and 163,634,160 ordered assignments. Current profile coverage is 20,930,794/36,583,088, five of seven strata complete; 19/29 profiles complete, with five structural exclusions tracked separately. All historical checks, ordinary full gate and 243 previously audited Lean declarations remain unchanged. The full historical suite was not repeated locally; no new Lean certification or unrestricted proof is claimed. This archive includes unchanged R80–R86 dependencies for direct R79 overlay and requests Python-only verification.

## Disjoint witnesses for minimum quota bases

For a matching M let F(M) be the original rows it misses. A basis hits
every nonempty F(M). In Basis.lean, Separated.bound proves that k pairwise
disjoint nonempty failure sets still unhit by the retained rows require
at least k additional rows. Indeed extend_branch spends one row on the
first matching, and disjointness leaves every later matching undetected.
Separated.lower specializes this to a lower bound on every basis.

Run python basis_checks.py to reproduce the labeled census. For maximum
degree D with 3D > n, use every positive demand
|E(S)| - (D-1) floor(|S|/2), excluding graphs where a demand exceeds
floor(|S|/2). Each matching edge internal to S earns one unit.

| n | graphs | sum of minimum sizes | certificates needing nonsingletons | strict gaps |
|---|---:|---:|---:|---:|
| 5 | 925 | 1005 | 80 | 0 |
| 6 | 30304 | 28706 | 296 | 0 |

The search can discard strict supersets because replacing a witness by
a smaller nonempty failure set preserves disjointness. A minimal singleton
conflicts with no other minimal set. Otherwise compare taking and skipping
the first set. The census checks witness membership and disjointness on
the original masks and independently computes minimum sizes by downward
closure of insufficient row selections. These are Python results.

Does equality persist for these graph demands? Arbitrary credits do not
suffice. Give each edge of a three-edge star its own unit-demand row,
credited only by that edge. The minimal failure sets are all three pairs,
so one disjoint witness is possible but two rows are necessary. This
example has no matching meeting all rows and is outside the census.

## Residual quota bases with bounded overlap

A matching gives a mask of the rows it misses. Discard empty masks and
strict supersets. Hitting the remaining masks suffices, and replacing a
witness by a smaller nonempty mask can only decrease row loads.

In Overlap.lean, Witnesses allows repeated matchings. Each must pass every
retained row and miss an original row. If each original row detects at
most c entries, any extension by k rows detects at most kc entries.
The proof of overlap_bound filters away the entries detected by the first
added row and inducts on the rest. For positive c the rounded lower bound
is the ceiling of list length divided by c. Repeating each separated
witness twice recovers the disjoint bound at capacity two.

For example, on a star with four leaves, take three unit quotas on the
sets consisting of the center, leaf 4 and leaf i for i from 1 to 3.
The fourth edge passes all quotas. The first three single-edge matchings
miss the three distinct pairs, giving a bound of two versus one by
separation. These are chosen quotas, not claimed to arise from the
maximum-degree removal formula.

Run python overlap_checks.py to enumerate all 167 antichains of nonempty
masks on four rows, including the empty family. The recurrence skips a
mask or takes it and revisits it with updated loads. A second use blocks
a third. Against exhaustive subset minimization, capacity two improves
30 bounds and attains 165 minima. The exceptions are all pairs (minimum
three) and all triples (minimum two). In either case selecting a row of
the first mask leaves respectively all pairs or the single triple on
three rows. These require two or one more rows. The Lean theorem
branch_obstruction justifies combining these residual certificates.
Taking the better of the direct and one-step bounds is exact throughout
this finite test.

With seed 87, 790 of 1000 order-seven draws and 995 of 1000 order-eight
draws passed the degree and subset screens. Separation already attained
every minimum in this sample. Draws can repeat. Whether separation can
fail for the graph-derived quotas remains open here.

## Complete refutations and a sharp depth obstruction

In `Refutation.lean`, `refutation_iff` characterizes the failure of
`Extend` for arbitrary retained rows and budgets. At an internal node
choose any undetected bad packing. Every possible extension must add
some row it misses. Refute each such choice with one fewer slot.
At a leaf, a list of more than k c residual witnesses with load at most
c per row rules out k slots. Completeness follows by induction on k.
At zero a single undetected packing suffices with c = 1. Duplicating
it also works with c = 2. This is a classical existence proof.

Run `python -B refutation_checks.py` for the finite experiment.
Failure masks are nonempty sets of missed rows. Retain only minimal
masks, since hitting them hits every failure. For each antichain on
five labeled rows compute the minimum hitting size t by brute force.
The empty family has t = 0. For the other families the minimum depth
to refute t − 1 slots with capacity-two leaves is distributed as follows.

| Splits on longest path | Families |
|---:|---:|
| 0 | 6851 |
| 1 | 726 |
| 2 | 2 |

The search minimizes over pivots and maximizes over their children.
Replay checks every pivot, branch and leaf load independently of the
optimizer. Only the families of all pairs and all triples need depth two.

**General depth formula (informal).** Take all r-subsets of n rows,
2 ≤ r ≤ n. The minimum hitting size is n − r + 1 by complementation.
After each choice the remaining masks are all r-subsets on one fewer
row. With m rows left the remaining budget is m − r. Any capacity-two
leaf has at most floor(2m/r) witnesses by counting incidences. For
r ≥ 3 and m ≥ r + 1, (r − 1)(m − r) ≥ 2(r − 1) ≥ r,
so 2m/r < 2(m − r) + 1. No leaf works until m = r, when one
witness suffices. Thus depth is exactly n − r. For pairs the bound
is m, insufficient for m ≥ 4. At m = 3 the triangle works, giving
depth max(0, n − 3). These depths hold for every pivot strategy.

These abstract families occur even with a feasible matching for
arbitrary credits. Use a star with one edge per r-subset and one
additional edge. Each row demands one and credits every edge except
those indexed by sets containing that row. The additional edge satisfies
all rows, and the empty matching misses all of them. This construction
does not establish a depth lower bound for induced-subgraph quotas.

## Eliminating a pivot without branching

Keep one packing per inclusion-minimal nonempty set of missed rows.
For a pivot set P, intersect all retained sets meeting P, including P.
If the intersection contains r, select r and delete the sets containing r.
Any cover must choose some s in P. Replacing s by r preserves coverage
of every representative, hence of every failure by inclusion. Every
surviving failure still contains a surviving representative. These are
peel_iff and Catalog.dropHits in Peeling.lean.

Every deleted set contains r, so a disjoint family loses at most one
member. Conversely every surviving set avoids P, so P extends any
residual disjoint family (peel_separated). Thus both optima drop by
exactly one. If the process empties the family, the selected rows and
the pivot packings certify each other's optimality. A stalled search
alone gives no evidence of a gap. For example the four edges of a
four-cycle admit no step and both optima equal two.

Run python peeling_checks.py with NetworkX (tested with 3.7). Among
7,580 antichains of nonempty subsets of five rows, 4,752 leave a
nonempty remainder and 3,132 have a strict separation gap. The script
checks both recurrences and compares basis size with all 32 choices.

Of the 1,044 seven-vertex classes in graph_atlas_g, 975 satisfy
3 Delta > 7 and the induced subset bounds. All 975 reduce completely
using the maximum-degree removal quotas, with 746 steps total and
15 classes using a nonsingleton pivot. This includes empty families.
The census is computational. It leaves open whether larger eligible
graphs always admit complete elimination.

## Odd induced stars and arbitrary witness capacity

Let F be a nonempty antichain of nonempty subsets of n row indices.
Make a simple star with two leaves labelled by each member of F and
two more labelled by the empty set. Row i demands one edge induced
by the centre and all leaves whose label omits i. Each set has odd
order at least three. Either universally included edge satisfies all rows.

A singleton matching misses exactly its label. The empty matching
misses every row, a redundant constraint because F is nonempty.
Thus a sublist detects precisely when its indices meet every member
of F. Star.detects_iff_hit proves this for general centre-containing
sets with some excluded incidence, including both edge orientations.
The duplication and parity argument is informal. Demands are prescribed
units. Realization under maximum-degree removal quotas remains open.

### Exact depth for complete r-uniform labels

Use all r-subsets, with 2 ≤ r ≤ n. The induced sets have equal order
3 + 2 binom(n−1,r). Fix positive integral witness capacity c, allowing
repetitions. Start one below the minimum basis size, at budget n−r.
After any splits the m remaining indices support all r-subsets and
the budget is m−r. The empty matching disappears after the first split,
and even at the root it consumes at least r incidences per copy.

The maximum witness count is exactly floor(mc/r). For the upper
bound sum all row loads. For attainment write the m indices in
cyclic order c times, cut consecutive disjoint chunks of length r
and discard the last incomplete chunk. Each chunk has distinct
indices and is an available label. No index appears more than c
times. Consequently a leaf works exactly when

    c (r−1) (m−r) ≤ r (c−1).

Every pivot leaves the same parameters in every child. Hence the
minimum worst-case depth is

    max(0, n−r − floor(r(c−1)/(c(r−1)))).

The floor is zero for c < r and one for c ≥ r. Even allowing
unbounded finite capacity chosen separately at each leaf saves
at most one split over capacity one on these instances.

Running star_checks.py enumerates actual matchings and checks all
32 retained subsets for each of 7,579 nonempty five-row antichains.
Keeping the empty-matching pivot gives 6,851, 726 and 2 instances at
depths zero, one and two respectively for capacity two.

### Exact extension budgets on odd stars

StarBudget.lean proves that arbitrary finite hitting-set extensions occur
in the induced unit-demand model. Take a nonempty family of masks, each
meeting the candidate pool. Make two leaves per mask and two more for
the empty mask. Index i keeps the centre and every leaf whose mask omits
i. Thus its induced order is three plus twice the number of original
masks omitting i (odd_order). With distinct mask lists the enumeration
has no repeated vertices (simple_twins). Either universal leaf gives a
one-edge packing satisfying every row.

For any previously retained indices, budget_iff identifies the least
additional row budget with the transversal number of the still unhit
masks restricted to the pool. The backward translation from rows to
indices chooses a pool preimage separately for each occurrence. This
preserves length even when rows coincide. The nonempty family assumption
matters because the empty packing misses every row even when no leaf
excludes any index.

Run python star_budget_checks.py to compare matching enumeration after
merging equal induced sets with direct index optimization. Across all
127 nonempty families of nonempty masks on three indices, all covering
pools and all retained subsets, the minimum extra budgets 0 through 3
occur 1255, 1291, 326 and 16 times. This reduction concerns arbitrary
induced unit quotas. It does not show that the rows arise as tight
odd sets in an overfull-conjecture instance.

## Budgeted search on arbitrary stars

In StarSearch.lean, OverfullConjecture.Quota.Star.search_extend_iff decides Extend for a star with its centre
absent from the leaf list, all rows containing the centre, and at least
one leaf excluded by a pool row. The last hypothesis matters. If no
pool row excludes a leaf, the empty packing can still miss a nonempty
pool while the list of leaf constraints is empty.

For each leaf excluded by some pool row, list the excluding indices
from both the pool and the retained list. Drop constraints already met
by retained indices. Branch on a pool index in the first remaining
constraint and delete every constraint containing it. Completeness
follows by erasing one occurrence of that index from a feasible list.
Every surviving constraint still has its witness. Neither duplicate
indices nor equal induced rows require a uniqueness assumption.

With at most d eligible entries per constraint, the search has at most
d^j nodes at depth j <= k, apart from the cost of list operations.
Thus bounded exclusion width and budget together control the search.
This result does not establish a width bound for tight odd sets.

Run python star_budget_checks.py. In addition to the 2,888 covering
cases above, 4,032 cases have both active and inactive masks. Their
minimum budgets 0, 1 and 2 occur 2,208, 1,668 and 156 times. All four
budgets per case agree with direct matching enumeration (27,680 tests).

## Sunflower compression for star extensions

In StarSunflower.lean, compressed_extend_iff applies after removing
constraints already met by retained rows. Project attention to the
eligible pool. Suppose a block of more than k masks shares a core C
and no eligible index outside C occurs in two block positions. Every
solution of size at most k meets C. Indeed, if it avoids C, erase one
witness for the first mask. Separation guarantees all later masks
still have witnesses. Induction bounds the number of positions by the
original solution length, even for lists with repetitions.

Thus replace the entire block by C, preserving the remaining constraints.
An empty eligible core certifies failure. The graph corollary takes the
block as a prefix of the residual list. The Python experiment chooses
arbitrary positions since witness membership is invariant under reordering.
The Lean theorem verifies a supplied reduction, not the block finder.

Run python star_sunflower_checks.py. Across all multisets of up to five
masks on three indices (including empty masks), eight pools and budgets
zero through three, repeated contraction preserved the exact witness set
in 41,184 cases. It shortened 24,425 instances and produced an empty
mask from initially pool-covered masks in 1,200. Recompute reductions
when raising the budget. For masks {a,b}, {a,c}, {a,d}, budget two
forces a, while budget three admits {b,c,d}. This example concerns
witness preservation. To change feasibility itself, remove a from the
pool. The resulting three singleton constraints need exactly three choices.
These are unit-quota star results. Realizability by tight odd sets remains open.

## Weighted packing and pruning the eligible pool

StarPacking and StarSlots work with the unit-quota star residual. Choose
a list P of residual masks, allowing repetitions as integer weights.
Write W for its length and L(i) for the number of entries containing i.
If every eligible index outside C has load at most d, then W > kd
forces every witness of size at most k to meet C. Delete any masks
containing all eligible members of C and insert C. The proof permits
retained masks to contribute to P. With C empty this tests infeasibility.

For example, adjoin a common hub to each edge of a five-cycle. At
budget two the five masks force the hub since 5 > 2 times 2. A
sunflower with this core would need three disjoint cycle edges, which
would require six vertices. This separates the single core tests.

Now bound loads on the whole pool by d. Fix a selected i and erase
one occurrence from the witness. The remaining choices must cover
the W - L(i) entries missing i. Hence L(i) >= W - (k-1)d for k positive.
At equality W = kd with d positive, every witness uses exactly k slots,
each of load d, and every entry is covered exactly once by counting
incidences. The Lean pruning theorem uses only the load inequality.
It preserves witnesses even with slack. Recompute d after pruning
while keeping the original residual masks fixed. In particular, the
graph theorem keeps the original pool when defining Extend.

Run python star_slot_checks.py. All multisets of up to four masks on
four indices, budgets zero through four, gave 24,225 instances. Direct
subset enumeration verified 179,062 certified core replacements and
all iterated pool reductions. Pruning shrank the pool in 2,270 feasible
instances. In 72 feasible instances the weighted final pool was a
proper subset of the one obtained after discarding multiplicities.
These are abstract mask experiments. They do not establish which
families arise from tight odd sets in the unrestricted conjecture.

## Branch-specific weighted obstructions for stars

In StarBranchPacking.lean, write the residual masks as m :: ms and
the remaining budget as k+1. For a candidate i in m, delete all masks
hit by i. Choose a multiset P of surviving masks and let d bound the
number of occurrences containing any single pool index. If |P| > k d,
no completion containing i exists. Indeed, after spending one choice on
i, each remaining choice covers at most d occurrences. The multiset
and cap can differ between candidates.

The theorem prune_first replaces m by any sublist in the sense of
membership that retains every eligible candidate without such a
certificate. An empty replacement refutes the instance. The theorem
pruned_extend_iff transfers this test to star extension under the
same hypotheses as search_extend_iff. Certificate discovery is external.

For K4 edge masks with budget two, every weighted packing has total
load twice its weight, so the maximum vertex load is at least half
the weight. The strict global test always fails. Either endpoint of
the first edge leaves a triangle with three masks and cap two for
one remaining choice. Both branches therefore fail. For a triangle
plus a disjoint edge at budget two, weighting the edge twice gives
five occurrences at cap two. No subset with unit weights suffices,
since a matching has size at most two and there are only four edges.

Run python star_branch_packing_checks.py. For every nonempty simple
graph on five labelled vertices, every first edge and budgets one
through three, weights from zero to two preserved the exact set of
budget-feasible vertex covers across 15,360 cases. The rule emptied
7,440 first masks and narrowed 1,760 to one endpoint, all of the
latter feasible. These counts concern abstract masks. They do not
establish realizability by tight odd sets or completeness in general.

## Separately rounded packing bounds for star extension

For a block B of eligible indices, use only residual masks whose
intersection with the pool lies in B. Count repetitions as separate
occurrences. With positive load cap d and weight W this forces at
least ceil(W/d) choices in B. The strict test W > q d also handles
d = 0, when any positive weight certifies an impossible mask.
BlockBound (in the Quota.Star namespace) removes each
charged block from the available indices. Its soundness proof splits
the actual choice list, so repeated choices and overlaps outside the
pool cause no problem. The theorem blocks_prevent_extension transfers
the sum to the star problem under the search equivalence hypotheses.

For t disjoint triangles, each block forces two choices at cap two.
Even arbitrary global weights give at most ceil(3t/2) after rounding,
by summing loads over all vertices. This gap persists if extra edges
connect the triangles, since internal masks alone certify the bound.
In particular K6 gives four versus three, still short of five.

Run python star_blocks_checks.py for all labelled six-vertex graphs.
For each induced block, match arcs in the bipartite double graph.
Forgetting orientation gives a packing of cap two. A checked cover of
the double graph of the same size M proves optimality. Indeed, each
original edge of weight w contributes w to each of its two arcs, so
a cover of M copies of vertices has 2W ≤ M d at any cap d. Thus the
best single rounded bound is ceil(M/2). The recursion tries every
bipartition up to symmetry and discards crossing edges. A singleton
side cannot improve the single bound by itself, and can be merged
into another block without decreasing its packing value.

Of 32,768 instances, global rounding was exact on 26,964. Block
rounding closed 4,105 further gaps and reduced the unique gap of
two to one. The other 1,698 gaps of one remained. Exact sizes came
from independent cover enumeration. These are abstract edge masks,
with no claim that arbitrary instances arise from tight odd sets.

## Complete rounded bounds for star masks

StarLayers.lean proves layer_extension_iff under the same free-center,
center-incidence and live-leaf assumptions as search_extend_iff. A failed
extension with budget k is equivalent to a LayerBound of k+1 on the
residual masks. This characterizes the star subproblem only.

Each row certifies a lower bound on the number of selected occurrences
inside its support. If every eligible index occurs in at most d supports
and none occur outside the parent support, then the sum of row bounds
is at most d times the parent count. LayerBound.sound proves this by
counting occurrences, so both repeated rows and repeated choices work.
The strict test sum > q*d also works at d=0 for an impossible system.

For completeness, keep the original masks fixed and count only indices
outside a list K of previous choices. At budget zero a surviving mask
gives one unit there. At failed budget k+1, each i in the pool leaves
a failed budget k after adjoining i to K. Otherwise prepend i to a
successful solution. Induction gives n rows of value k+1 for a pool of
length n. Every available index misses at least its own row, so the cap
is n-1. For n positive, n(k+1) > (n-1)(k+1), proving k+2. An empty
pool with a surviving mask admits a direct zero-cap charge. This proof
allows repeated indices and choices already in K. The resulting tree
can grow exponentially. Completeness makes no efficiency claim.

### Deletion depth on simple graphs

Run python star_layers_checks.py. Depth zero uses the optimal disjoint
block bound from star_blocks_checks.py. Each additional level permits
averaging all single-vertex deletions with cap n-1 and rounding up.
Disjoint sums remain free at each level. On at most three vertices the
base is exact by inspection. Independent cover enumeration checks all
32,768 labelled graphs on six vertices.

| First exact depth | Graphs |
| --- | ---: |
| 0 | 31,069 |
| 1 | 1,692 |
| 2 | 6 |
| 3 | 1 |

The six depth-two cases are K5 plus an isolate. Only K6 needs three.
These are minima for this recurrence, not for arbitrary LayerBound
proofs. For K6 a single packing gives 3, and splitting into two triangles
raises this to 4 already at depth zero. Each K5 deletion has base 3,
so the first average gives only 4. A depth-one K4 gives 3, hence a
depth-two K5 gives 4 and a depth-three K6 gives 5.

## Sharp depth for clique masks

For the edge masks of K_n, n >= 2, the least number k of overlapping
rounds above BlockBound is the least k with n <= 2^(k+1)+1. Count
vertices once each in the pool. This is a certificate depth result
for the star subproblem. Realizability as tight odd sets is separate.

StarRank.lean proves the lower bound for any Robust system. Every mask
has at least two eligible occurrences and survives exclusion of any one
index. Thus taking the pool except for one supported index hits every
mask. A positive certificate on N supported occurrences has value at
most N-1, even if the pool contains duplicates.

Write r = 2^(k+1). Ranked.bound proves that a value b satisfies

    b(r+1) <= Nr.

Indeed start at r=1 for individual masks. Suppose a rounded combination
with cap d proves q+1. Summing the child inequalities and applying the
cap gives q(r+1) < Nr after cancellation (d=0 is impossible). Write
N=q+2+t by the spare occurrence argument. Then q < (2+t)r, hence
q+1 <= 2(1+t)r. This is exactly the new inequality at 2r.
The first doubling applies separately to each BlockBound charge,
and the resulting inequalities add on disjoint supports. Disjoint
sums at higher levels also preserve the inequality by addition.
Ranked.threshold specializes to b >= n-1, the clique cover number
since any two omitted vertices leave their edge uncovered.

For the converse start with an edge or a triangle at depth zero.
If all cliques up to size s are available, take s < n < 2s and put
the n vertices in cyclic order. Use each length-s window once.
Every vertex occurs s times and n(s-1) > (n-2)s, proving n-1.
Smaller positive certificates can be padded with one copy at cap one.
Thus s advances to 2s-1, starting at three. Ranked.uniform formalizes
the combination given the child proofs and load bounds. StarClique.lean now formalizes the cyclic construction.

Run python star_rank_checks.py. It checks the cyclic loads and rounding
through n=513. On all 32,768 labelled six-vertex graphs, augmenting the
deletion recurrence with these clique proofs gives first exact counts
31,069, 1,698 and 1 at depths zero, one and two. The six K5 plus isolate
graphs improve because five triangles of load three give four directly
on the K5. K6 then uses six K5 rows of load five. The density theorem
rules out a one-round proof for K6 even with arbitrary repeated rows.


## Exact clique depth and shorter uniform schedules

Ranked.clique works on an indexed subclique of an available mask. Each
pair must occur as a two-element constraint in either order. At each
step use s = min(n, 2^k + 1) for depth k > 0. Rotation is injective
on the first s offsets. For a fixed vertex at position x, each window
containing it starts at x-v modulo n for some offset v < s. Bounding
the distinct starts by the length of this inverse list gives the load
cap even when s = n and all masks coincide. Ranked.clique_iff combines
this construction with the density obstruction. On a duplicate-free
robust pool of n >= 2 vertices containing every pair, a Ranked proof
of n-1 at depth k exists exactly when n <= 2^(k+1) + 1.

A separate optimization (paper and Python) fixes the width s and
child value s-1. Among m rows the peak load is at least ceil(ms/n)
by counting incidences. Split the first ms entries of the periodic
vertex sequence into consecutive chunks of length s. Each chunk is
simple since s <= n, and every load is a floor or ceiling of ms/n.
Thus the minimum row count is the first m satisfying

    m(s-1) > (n-2) ceil(ms/n).

The full orbit guarantees termination for n < 2s. At n = 2s-1
no shortening is possible. If m < n and d = ceil(ms/n), then
m <= 2d-1. For d < s the resulting total is at most
(2d-1)(s-1) <= (2s-3)d. For d = s use m <= 2s-2 and s >= 2
to get the same upper bound. This argument concerns uniform rows
only and does not optimize mixed widths or recursive proof size.

star_rank_checks.py independently enumerates multisets of rows through
order six for every eligible width. At minimum depth, taking the largest
allowed child width for each order 4 through 513 reduces the combined
top-level row count from 131,835 to 30,288.

## Exact clique bounds at every positive rank

Let the pool have n >= 2 distinct indices and contain a constraint for
each pair in either order. Assume Robust, allowing additional rows.
For rank k >= 1 put r = 2^k. Ranked.spectrum proves that a positive
target b on the full pool is attainable exactly when

    b <= n-1    and    (b-1)(r+1) < nr.

Thus the maximum is min(n-1, ceil(nr/(r+1))). For example, at n = 9
and rank one the earlier density bound allows seven. The new maximum
is six. The strict inequality matters because the ratio is integral.

For necessity, each child on t indices has value at most tr/(r+1)
by Ranked.bound. Sum over children and use the per-index load cap d.
The total is at most ndr/(r+1) and must strictly exceed (b-1)d.
Ranked.strict proves this for arbitrary robust systems and masks.
The cap b <= n-1 follows separately from the parent density bound.

For sufficiency use all n cyclic intervals of width s = min(n,r+1).
Each child attains s-1 by Ranked.clique and each index occurs s times.
When s = n the resulting ratio is n-1. Otherwise it is nr/(r+1).
Ranked.aggregate permits every positive target up to its ceiling.

The independent Python recurrence starts with disjoint triangles
and a possible pair, attaining floor(2n/3) at rank zero. At each
subsequent rank it scans all child sizes up to n for maximum value
per index. This density bounds every mixture by the load argument,
and a full orbit of the maximizing size attains the rounded bound.
Running python star_rank_checks.py checked orders 2 through 513
at ranks 1 through 10. Of 5,120 optima, 2,809 improve the upper
bound obtained by rounding the parent density down. These results
concern Ranked certificates, not the underlying graph colouring claim.

## Minimum top-level load for every attainable clique target

Keep the hypotheses of the spectrum theorem. For positive rank k,
put r = 2^k, w = r+1 and write the target as q+1. For an attainable
target set g = nr - qw > 0. The minimum possible cap is

    d = ceil(w/g).

Ranked.load_bound proves necessity for any robust system on a mask
of size n. Child values sum to at least qd+1 by integrality. Summing
the density inequalities and counting incidences gives

    (qd+1)w <= ndr.

Hence dg >= w. At n = 2r+1 and target n-1 the gap is exactly one.
Ranked.frontier_load therefore forces d >= w even with arbitrary
mixtures and repetitions. The cyclic construction meets this bound.

For sufficiency on cliques, let B = qd+1. If n < w then g >= w
since q <= n-2, so d = 1 and a single child of size q+2 works.
Otherwise partition B into parts of size r and one positive remainder
if needed. For each part v use a child on v+1 indices worth v by
Ranked.clique. The total number of slots is

    B + ceil(B/r) = ceil(Bw/r) <= nd.

Read consecutive chunks of these lengths from the periodic sequence
of all n indices. Each chunk has distinct entries since w <= n.
Each index occurs at most d times, proving sufficiency. This general
construction is a paper proof. For example at n = 8, k = 2, target
7, the cap is 3. Four rows of size 5 and one of size 4 use 24 slots.

The check_loads experiment in star_rank_checks.py independently
optimizes child values by unbounded knapsack on the slot budget.
The same periodic argument realizes any packing. Unused slots are
allowed via zero-value unit fillers. Caps through w suffice by the
cyclic spectrum construction. Orders 2 through 65 and ranks 1 through
6 gave 11,308 minimum caps, including 4,689 mixed-width witnesses.
These bounds concern the final aggregation only.

## Simultaneous limits on row count and load

At positive parent rank k put r = 2^k and write n-1 = (r+1)h+t with
0 <= t <= r. For at most m children and load at most d, set S = nd.
The density relaxation gives the following upper bound on total child value

    min(floor(rS/(r+1)), floor((tS+(r-t)hm)/(t+1)), m(rh+t)).

A bound at most qd rules out target q+1 for this step. At n = 8,
k = 2, d = 4, m = 5 the three entries are 25, 24 and 30. Target 7
requires 25. Six rows suffice with widths 7,5,5,5,5,5 and values
5,4,4,4,4,4. The minimum row count can increase with the allowed
load when the denominator d is fixed to that load. At d = 3 the
five-row witness in the preceding section works.

For a child of value v and width v+e, density gives v <= re.
Width at most n then implies both v <= rh+t and

    v <= te + (r-t)h.

Indeed for e <= h the latter line dominates re. For e >= h+1
the width constraint gives v <= rh+t, where the line starts at
e = h+1. Sum the three bounds and use total overhead at most
S-B for total value B. Ranked.row_plan gives the reduction for
arbitrary robust systems on the whole pool.

RowPlan.feasible_iff proves the converse for integer plans. Spend
up to S-B overhead units on full blocks worth r each, at most h
per row. Then spend any remaining units on one block worth t per
row. The three entries correspond to stopping during the full
blocks, during the partial blocks, or after both. Trim excess
value while retaining the overhead. Drop zero-value rows.

The bounded knapsack in check_row_budgets optimizes over all widths
from zero through n and checks the loads of the relaxed plans. Across orders
2 through 40, ranks 1 through 4, loads 1 through 8 and row budgets
1 through 9, all 11,232 optima agreed. The middle term strictly
improved both other bounds in 710 cases.


## Exact clique plans for positive child rank

The density relaxation loses information. For example, take one row,
n = 10, d = 1 and parent rank 2. Density permits value 8, but a
rank-one child would need 7 times 3 strictly below 10 times 2.
Value 7 is attainable. Thus the earlier proposed realization of
every density plan fails even without overlaps.

Write j >= 1 for the child rank and R = 2^j (so r above is 2R).
Ranked.clique_plan_iff proves an exact equivalence on a nodup robust
pool containing all pairs. To attain total b with at most m children
and load at most d, choose at most m integral widths w in [0,n]
summing to at most nd. Assign nonnegative values summing to b with

    v <= F(w) = min(max(0,w-1), ceil(Rw/(R+1))).

Necessity uses the incidence budget, the spare vertex forced by
density for positive values, and Ranked.strict. For sufficiency,
write the widths consecutively around the cycle. After l complete
laps and j' further positions, index i has load at most l plus
the indicator of i < j'. This invariant survives discarded zero
rows. Each retained interval is injective, including across the
wrap, so the indexed clique construction supplies its exact value.
This proves the family criterion in Lean. For a parent step compare
the maximum total strictly with qd to certify q+1.

There is also a short numerical algorithm (on paper and in Python).
With overhead allowance e, the best row value is

    G(0) = 0,    G(e) = min(F(n), R(e+1)) for e >= 1.

Indeed the strict inequality at width v+e reduces to v <= R(e+1).
For any positive v satisfying the bound use width min(n,v+e).
Both candidate widths satisfy the spectrum constraints. Zero uses
width zero. The increments of G start at at most 2R and then are
R until the cap, with a possible partial increment and then zeros.
Thus moving one allowance unit from a larger to a smaller row when
they differ by at least two never decreases capacity.

For m > 0, split z = am+c with 0 <= c < m. The best capacity is
C(z) = (m-c)G(a)+cG(a+1). At slot budget S the optimum is

    max over 0 <= z <= S of min(C(z), S-z).

Every actual plan supplies its own z. Conversely trim the balanced
values to the desired sum and use the widths above. Binary search
for the first C(z) >= S-z and test that point and its predecessor.
For m = 0 the optimum is zero.

check_exact_budgets compared this algorithm with a width knapsack
for n = 2..40, child ranks 1..4, d = 1..8 and m = 1..9. All 11,232
cases agreed, with 4,135 strict gaps from the density relaxation.
check_prefixes tests every five-width sequence for n = 2..7.
For rank-zero children see Ranked.base_plan_iff below.

## Exact allowance test and a closed formula for clique budgets

StarCapacity.lean proves CliquePlan.balanced_iff and
Ranked.clique_capacity_iff. For a proposed total b <= S and m > 0,
take z = S-b and divide z = am+c. Feasibility is equivalent to
b <= C(z). The proof allows unused slots. A row given allowance e
can attain every v from zero through G(e) at width min(n,v+e).
For the upper bound use t = G(a+1)-G(a). Lean proves for every e

    G(e) + ta <= G(a) + te.

Summing this bound charges only actual overhead. The e = 0 case
allows padding to m rows, and nonnegative slope allows using all z
in the upper bound. Equality on the two adjacent allowances gives
the matching construction by trimming row values. This removes the
integer plan existential from the robust clique test.

The following further simplification is on paper and in Python.
Put P = F(n), L = min(P,2R). The piecewise linear interpolation of
G on nonnegative reals is the minimum of the lines Lx and P when
P <= 2R. Otherwise write P = qR+u, 0 <= u < R, and include also

    R(x+1),     ux + qR - u(q-1).

Indeed the first segment ends at 1, the slope R segment runs from
1 to q-1, and the last segment rises from qR to P on [q-1,q].
A zero-length middle segment and a horizontal last segment are fine.
These slopes decrease weakly, so each extended line lies above the
whole curve and at least one is tight everywhere.

C(z) is m times this interpolation at z/m. Each line tx+h therefore
imposes precisely (1+t)b <= tS+hm after substituting z = S-b.
Taking the minimum of the integer quotients gives the optimum with
at most four bounds, without a search. The first bound ensures b <= S.
For m = 0 the constant line forces zero directly.

star_rank_checks.check_closed_value compares this formula against a
width knapsack using the original strict inequality, independently
of the peak formula. It covers n = 2..42, R in {1,2,3,4,8,16},
m = 0..6 and every S = 0..6n+2. The extra R values are arithmetic
tests only. The ranked family equivalence assumes R = 2^(k+1).

## Rank-zero clique rows and simultaneous loads

Ranked.base_iff proves that an available clique of width w in a
duplicate-free robust pool supports value b exactly when 3b <= 2w.
The construction in StarBaseClique only needs the pair rows within
the chosen list. Each triangle charges its three edges at load two,
then removes its three vertices. An odd remaining unit uses one edge.
Thus b costs exactly ceil(3b/2) vertices, including b = 0.

Ranked.base_plan_iff in StarClique makes RowPlan 2 exact on a whole
clique of order n >= 2. With at most m rows and load d, seek c <= m
and e with RowPlan 2 n c b e and b+e <= nd. Necessity follows from
Ranked.row_plan. For sufficiency, each row of value v and overhead u
has 3v <= 2(v+u). The same cyclic placement proof now serves both
rank regimes. Injectivity on each interval lets the triangle proof
run locally, and the prefix invariant bounds all loads simultaneously.

An explicit optimizer (Python and paper) sets S = nd, h = floor(n/3),
T = min(hm, floor(S/3)). Fill T triangles in row order. If n mod 3 = 2
then every row still fits an edge. Otherwise only m-floor(T/h) rows
have space, and h is positive. Put one edge in each of the last E rows,
where E is the smaller of that available count and floor((S-3T)/2).
When T < hm the remainder has at most two slots and some row has
room, so 2T+E reaches floor(2S/3). When T = hm and n mod 3 is 0
or 1 the row bound 2hm is attained. In the remaining case each row
of width w and value v satisfies 2v <= w+h because its minimum width
is v+ceil(v/2) and v <= 2h+1. Summing gives the final upper bound
floor((S+hm)/2), attained unless the row maximum binds first.

star_base_clique_checks.py checks 3,510 schedules against an independent
width knapsack for n = 2..40, m = 0..9, d = 0..8. In particular
(n,m,d) = (4,3,2) needs two triangles and a spare edge for value five.

## Positive-rank clique maximum from supporting lines

For rank k+1 put r = 2^(k+1), p = min(n-1, floor((nr+r)/(r+1))),
g(0) = 0 and g(e) = min(p,r(e+1)) for e positive. Here e counts
support slots beyond the score. With m rows and S slots, define

    t_a = g(a+1) - g(a)
    B_a = floor(((g(a)-a t_a)m + t_a S)/(1+t_a)).

CliquePlan.capacity_iff in StarCapacity proves that the attainable
scores are exactly the integers from zero through

    min(S, pm, B_0, ..., B_p).

Ranked.clique_max_iff transfers this to a robust clique with all pairs
available, n >= 2 and S = nd for a per-vertex load limit d. This is a
local result under the clique hypotheses. It leaves the general
edge-coloring conjecture open.

The slopes of g decrease weakly. The line at a dominates every row
and has nonnegative intercept, so padding to m rows preserves the
bound. A score b uses at most S-b overhead slots. Summing the line
gives b <= (g(a)-a t_a)m + t_a(S-b), yielding B_a. Conversely, for
m positive write S-b = am+c with 0 <= c < m. If a <= p, the bound
at this particular a rearranges to b <= (m-c)g(a)+c g(a+1).
If a > p both gains equal p and the peak bound suffices. In either
case balanced_iff constructs a plan. For m zero the peak bound forces
zero score. Thus the formula computes the maximum without searching
over candidate scores.

The Python implementation reduces the minimum to at most three
segments. Let L = max(1, ceil(p/r)-1), the first positive allowance
at saturation. Keep a = 0, 1, L-1. Every segment with 1 <= a < L-1
has slope r and intercept r, while every a >= L gives the peak bound.
The definition CliquePlan.capacity itself takes the full minimum.
Running python star_capacity_checks.py compares both versions with
a dynamic program enumerating legal row values at each width for
ranks 1 through 6, orders 2 through 41, 0 through 6 rows and all
slot budgets from 0 through 6n+2 (221,760 cases).

### Inverting ranked clique capacity

StarSegments.lean proves envelope_short and capacity_short. The three
indices used in Lean are 0, min(1,p), and max(0,floor(p/r)-1). When r
divides p the last index may already be saturated. The final rising
segment in that case is linear with slope r if it starts at a positive
allowance, so index 1 already covers it. Otherwise index 0 covers it.

For a target b with m rows, reject b > pm. At each retained index a,
write g = gain(a), t = gain(a+1)-g and h = g-ta. A positive slope
requires at least ceil(((t+1)b-hm)/t) slots. A zero slope costs nothing
extra because g = p. Taking the maximum of b and these lower bounds
gives the exact minimum S, by CliquePlan.minimumSlots_iff. Combining
with Ranked.clique_plan_iff gives minimum uniform vertex load ceil(S/n)
on a robust clique of order n >= 2. This concerns the ranked row model.

Run python star_minimum_plan_checks.py to reproduce 96,708 comparisons
with a minimum-cost dynamic program indexed by score. The solver divides
S-b among m rows as evenly as possible, using larger allowances first.
It fills scores greedily and assigns consecutive vertices cyclically.
For example n = 10, r = 2, m = 3, b = 19 gives peak 7 and S = 26.
Allowances 3, 2, 2 yield scores 7, 6, 6 and widths 10, 8, 8.
The maximum load is three. The check includes zero rows and tests the
first impossible score for each row count.
### Minimum rows under a load cap

StarRows.lean solves the other inverse problem. Fix score b and slots s.
Reject b > s. The peak forces at least ceil(b/p) rows when p > 0.
At each of the same three indices, rearrange the supporting inequality
to obtain

    h m >= b - t(s-b).

A nonpositive right side costs zero rows. A positive right side with
h = 0 rules out every finite plan. Otherwise round the quotient up.
The same convention handles the peak constraint pm >= b at p = 0.
Taking the maximum is sufficient by capacity_short. In particular,
at a = 0 the intercept vanishes and t = min(p,2r), so extra rows
cannot compensate for fewer than ceil(b/min(p,2r)) spare slots
when p,r > 0.

Ranked.minimumRows_iff substitutes s = n*d on a robust clique of
order n >= 2 with r = 2^(k+1). A finite answer c is attained exactly:
apply the equivalence with m = c, then with m equal to the witness
length to see that this length is at least c. The result concerns
ranked rows and does not settle the unrestricted conjecture.

For n = 10, r = 2 and b = 19, s <= 23 is impossible. The positive
allowance supports give 2m >= 19 - 2(s-19) and 4m >= 19 - (s-19).
Together with the peak 7 these give minima 5, 4, 3 at s = 24, 25, 26.
Three rows remain optimal thereafter.

Run python star_minimum_rows_checks.py for 379,840 comparisons against
an unbounded knapsack recurrence over legal (score,width) pairs for
orders 2 through 25. At multiples of n the check also constructs
23,023 plans with the predicted length and verifies each vertex load.

### Sharp saturation rank for clique plans

Write q = k+1 for the positive rank and r = 2^q. For order n >= 2,
the first rank at which every budget attains its unrestricted-rank
optimum is the least positive q with n-1 <= 2r. At and above this
threshold a score b fits m rows and s slots exactly when

    b <= (n-1) min(m, s-b).

Here subtraction truncates at zero. With a uniform vertex cap d on a
robust clique, substitute s = nd (Ranked.saturated_iff). Equivalently
the maximum score is min((n-1)m, floor((n-1)s/n)).

CliquePlan.positive_count proves necessity at every rank. Each positive
row spends at least one spare slot and scores at most n-1. Conversely,
at saturation even one spare slot per row allows the full peak n-1.
Use c = min(m, s-b) such rows and discard any remaining slots. The
balanced allowance theorem realizes every score up to (n-1)c.
For sharpness take m = d = 1 and b = n-1. The one available spare
slot caps the score at 2r, so every smaller positive rank fails.
CliquePlan.saturation_threshold formalizes both directions.

For individual budgets, CliquePlan.liftRank preserves each numerical
plan as rank increases. Indeed the row inequality rearranges to
v-1 < (w-v+1)r for positive score v and width w. Thus after the
impossibility test above, binary search on positive ranks through
saturation needs only O(log log n) balanced allowance tests for large n.
For n = 10, m = 1 and s = 10, scores 7, 8 and 9 first fit at ranks
1, 2 and 3 respectively.

Run python star_minimum_rank_checks.py for 422,100 comparisons with
an independent bitset recurrence over legal rows for n = 2 through 37.
The checks include zero budgets, nested reachable sets, the sharp
one-row obstruction and one rank beyond saturation. These conclusions
concern ranked clique families only. The general conjecture remains open.

## Pooling ranked clique budgets

Fix the rank k+1, order n, row limit m and total slot limit s. Write
C(j) for capacity with limits jm and js. In StarPooling.lean,
CliquePlan.pooling gives a single fraction u/q with

    C(j) = floor(ju/q),     1 <= q <= peak(n,2^(k+1)) + 1.

The key is to compare the five supports of shortBound before rounding.
Every numerator scales by j. Cross multiplication picks the same
minimizer for every positive j, and at zero all supports vanish.
Each segment denominator is one plus a gain increment, at most peak+1.
Ranked.pooling_iff specializes s to nd on robust cliques of order at
least two. With jm rows and load jd per vertex, score b is attainable
exactly when bq <= ju.

CliquePlan.pooling_period gives C(j+q) = C(j) + C(q).
CliquePlan.pooling_carry shows C(i+j) - C(i) - C(j) is zero or one.
Thus splitting j copies into separate jobs loses at most j-1 units.
A pooled solution may rearrange all rows across copies.

The loss bound is sharp even with uniform loads. Set r = 2^(k+1),
q = 2r+1, n = q+1, m = 2 and d = 1. The support at zero gives
C(j) <= floor(j n (q-1)/q) = jq - ceil(j/q). For 1 <= j <= q,
take j rows of width q scoring q-1 each. If j > 1, add one row of
width j scoring j-1. These rows are legal since a width w scoring
w-1 requires w < 2(r+1), and they use at most jn slots and 2j rows.
The clique realization theorem balances the loads. Hence C(j) = jq-1
on this interval, gaining j-1 over j separate jobs. Repeating the
q-copy plan and using the remainder proves equality for all j.
The reduced rate is (q^2-1)/q, so any additive period must be
divisible by q (iterate the period and take the limiting average).

Run python star_pooling_checks.py for 61,180 comparisons with a
width-based dynamic program, including 23,043 strict gains over
two-part splits. Separate checks cover the sharp family through
one period for r = 2, 4, 8. The direct row construction is on paper. The capacity and period are now formalized below.
The Lean results concern ranked clique plans only.


## Exact additive periods and the sharp rank bound

Write r = 2^(k+1), p = peak n r. In StarPooling, pooling_bounded
caps the denominator at min(p, 2r)+1 regardless of the clique size.
Indeed the first gain increment is min(p, 2r), and each later one
is at most r since truncating at p cannot increase an increment.
Taking the minimum of supports selects one rate for the entire ray.

CliquePlan.period_iff in StarPeriods gives a test
even for an unreduced representation C(j) = floor(uj/q). A shift d
is additive iff q divides ud. Necessity follows by repeating d
exactly q times, giving q C(d) = C(qd) = ud. Conversely an integral
shift commutes with flooring. Thus the least positive period is
q/gcd(u,q). For a rejected shift, take j = (-d) mod q. The two
fractional parts are nonzero and sum to one, witnessing a carry.

When p <= 2r, low_peak reduces capacity to min(pm, floor(ps/(p+1)))
for arbitrary row and slot budgets. In the uniform example above,
sharp_capacity and sharp_period show that p = 2r gives least period
2r+1. The identity p(p+2)+1 = (p+1)^2 rules out any cancellation.
Hence the rank bound is optimal even with load one per copy.

python star_pooling_checks.py also tests 7,002 shifts against the
row dynamic program, including explicit complementary witnesses for
all 5,598 rejected shifts. These results concern clique plans only.

## First segment at arbitrary peak

In StarFirstSegment.lean let g be the greatest score using one more
slot than the score, and put q = g+1. For any peak and s <= q m,
capacity_first gives C(1) = floor(g s/q). In particular, the peak
can exceed twice the rank parameter r. The origin support gives the
upper bound b = floor(g s/q). For the reverse inequality, set c = s-b
= ceil(s/q). Then c <= m and b <= g c, so balanced_iff applies with
zero base allowance and c extra allowances. This includes s = 0.

Scaling preserves the hypothesis. By first_period_iff a shift t is
additive exactly when q divides s t, since g = q-1. The least positive
period is therefore q/gcd(q,s), including period one for zero slots.
For s = q a + 1 and a < m, first_loss proves that every batch of
j copies through q gains j-1 over separate optimization. Indeed,
C(j) = g a j + floor((q-1)j/q) = g a j + j-1 for 1 <= j <= q.
For uniform loads take s = n d whenever the same hypotheses hold.
These results concern ranked clique plans.

Run python star_first_segment_checks.py to reproduce 36,634 capacity
comparisons, 17,294 candidate period tests and 1,866 sharp loss checks.
The optimizer enumerates legal widths independently of the support
formula. For each shift it checks every starting residue modulo q.

## Finite recovery and one-sided comparison of ranked clique plans

Write C(j) for the capacity with j copies of both budgets. Set
r = 2^(k+1) and H = min(peak n r, 2r) + 1. In StarRecovery.lean,
recover_iff gives a procedure using just C(1), ..., C(H). Pick any
index t maximizing C(t)/t. Then C(j) = floor(j C(t)/t) for every j.
Indeed pooling_bounded gives a rate u/q with q <= H. No sample
exceeds that rate, and sample q attains it. The earliest maximizer
is the reduced denominator, since equality requires q to divide u t.
This also handles zero capacity with earliest maximizer 1.

To certify C <= D for another plan, finite_dominance needs only
pointwise comparisons through H, even if D has much larger rank.
At q the inequality implies u <= D(q), so the rate of D is at
least u/q. Taking floors preserves this ordering. In particular,
every failure has a witness bounded by the left plan alone.

The uniform horizon 2r+1 is sharp for capacity samples. Put p = 2r
and use one row and p slots per copy on clique sizes p+1 and p.
Their first gains are p and p-1. The smaller plan scores (p-1)j,
while the larger gains exactly floor(j/(p+1)) more by the identity
p^2 = (p-1)(p+1)+1. Thus even identical budgets and rank can hide
a strict advantage through sample p. This example concerns slot
budgets and does not assume uniform per-vertex loads.

Run python star_recovery_checks.py for 28,308 DP score checks,
59,536 ordered profile comparisons and 59 sharpness checks.

## One late observation and the last possible tie

For two plans take p+1 to bound both horizons. StarRecovery.lean
(late_dominance) proves that comparing their scores at any single
t > p² decides pointwise dominance over all batches. This complements
the short prefix test when only a large pooled instance is available.

Suppose u/q > v/d but floor(ut/q) ≤ floor(vt/d). Put R = ut mod q.
Multiplying through gives

    t ≤ (ud - vq)t ≤ dR ≤ d(q - 1).

For d ≤ p this is at most p². If d = p+1 and q differs from d,
the bound improves to (p+1)(p-1). For equal denominators, cancel
q first to get t ≤ (u-v)t ≤ R ≤ p.

The endpoint is attained by actual plans. For 1 ≤ p ≤ 2r, one row
and one slot per copy on sizes p+1 and p give rates p/(p+1) and
(p-1)/p. At p² the larger plan loses exactly p/(p+1) to rounding
and both score p(p-1). At p+1 the scores already differ (late_sharp).
Thus p²+1 is the earliest threshold valid for every later sample.
This leaves open the choice of an isolated earlier sample.

Given score x at t > p², try u = ceil(qx/t) for each q through p+1
and retain the first with ut < q(x+1). This tests membership in
[x/t, (x+1)/t) using integers. The bound above ensures uniqueness
of the rate, and increasing q returns its reduced denominator first.
Run python star_late_checks.py for 181,675 rational decodings and
21,474 independent row-DP score comparisons.

## Exact leads between adjacent pooled rates

For positive q,d and ud-vq=1, let G(j)=floor(uj/q)-floor(vj/d).
StarGap.lean’s adjacent_gap (in the CliquePlan namespace) proves that G(j)
is at least t+1 exactly when j=q+qdt+da+qb for nonnegative a,b.
Thus the first such batch is q+qdt. The adjacent_tail lemma gives
the last failure d(q-1)+qdt. For consecutive first gains p and p+1
with one slot per row, unit_budget_gap gives d=p+1 and q=p+2.

There is also a counting interpretation. Each integer x in
(vj/d,uj/q] gives a=uj-qx and b=dx-vj-1. These are nonnegative
and da+q(b+1)=j. Conversely x=va+u(b+1) recovers the integer
from any such pair by ud-vq=1. So G(j) counts representations,
and its generating function is z^q/((1-z^d)(1-z^q)).
This bijection is a paper argument. The Lean threshold theorem
uses the slack uj-q(x+t) for the first integer x in the interval
when there are at least t+1 integers.

Run python star_gap_checks.py to compare representation counts with
323,601 rational gaps and 892 independently optimized clique gaps.
The tests include denominator one and check the first occurrence
and last failure for each lead from one through five.

## Permanent leads for arbitrary pooled rates

Let D = ud - vq be positive and L = t+1. The Lean theorem gap_residue
tests G(j) >= L by the strict inequality

    D j > d ((uj mod q) + qt).

Indeed, writing A = floor(uj/q), success means vj < d(A-t).
Multiply by q and use qA = uj - (uj mod q). Equality in the test
is a miss. Along each residue class modulo q the right side is fixed,
so success persists on that class. Thus gap_window reduces a claim for
every j >= N to the q tests starting at N, even for unreduced rates.

For each i from 0 through q-1 put B = floor(d ((ui mod q) + qt) / D).
Skip B < i. Otherwise the last miss on this class is B - ((B-i) mod q).
The maximum over classes exists since batch zero misses every positive
target. This takes q iterations independent of the size of the target.
For example 8/5 versus 4/3 has D = 4. For a lead of two the class
maxima are 0, 6, 2, 3, 4. Batch 5 succeeds but 6 fails, and every
batch from 7 onward succeeds. The uniform residue bound alone would
also certify 7 here. For a lead of three the last miss is 9, while the
uniform bound only certifies batches from 11 onward.

Run python star_tail_checks.py for exhaustive small numerator and
denominator tests and a separate comparison against legal-row DP.
The arithmetic scan stops once the real-valued gap reaches L, which
guarantees the rounded lead without using the residue criterion.

## Exhaustive verification through order nine by augmentation

Run python -B unlabeled.py. Delete any minimum-degree vertex of degree
d. Every remaining degree is at least d-1 and all vertices now at d-1
must be its neighbors. The generator tries exactly these necessary
conditions on each parent representative, so induction covers every
graph. The empty graph starts the induction.

Refinement orders subcells by vectors of neighbor counts. Individualize
each possible first vertex in the first unresolved cell and take the
lexicographically smallest resulting adjacency tuple. Isomorphisms
preserve all these choices up to relabeling. Skipped choices differ by
a transposition preserving the graph and the current cells. Conversely
equal terminal tuples give an explicit isomorphism.

Orders seven, eight and nine give 1044, 12346 and 274668 classes.
At eligible degree every odd-set obstruction precludes a coloring
because each color contributes at most floor(size/2) edges. Every
remaining eligible representative yielded an independently checked
coloring with the maximum degree as palette size.

## Order ten by saturation and tight-set contraction

For n=10, d=4,...,9, enlarge a graph satisfying all odd-set bounds
by adding edges while preserving those bounds and maximum degree d.
A coloring restricts to the original. In a maximal graph, either
all vertices below d form a clique, or some nonadjacent pair below
d lies in a tight odd set S. Indeed only an odd set containing both
ends can obstruct adding the missing edge.

In the second case s=|S|>1 and s(s-1)>=d(s-1), hence s>=d+1.
The average internal degree d(s-1)/s exceeds d-1, so S has maximum
degree d. The order-nine verification gives an internal d-coloring.
Each color misses exactly one vertex of S. The number of cut edges
is at most d by summing degrees on S. Contract S, discarding loops
and keeping multiplicities. An odd set containing the contracted
vertex expands to an odd set gaining exactly d(s-1)/2 internal edges,
so all odd-set bounds persist. Outside is simple on at most five
vertices. saturated.py checks every such outside graph up to
isomorphism and every admissible vector of incident multiplicities.
The cut edges have distinct colors in the contracted coloring.
At each vertex of S choose distinct missing colors for its cut
edges, possible by the degree bound. These choices are globally
distinct because each internal color misses just one vertex.
Permute the contracted palette to match, giving the desired coloring.

In the clique case prescribe the sorted degrees of the low vertices
and process them first with the clique prefilled. All future eligible
neighbors have prescribed degree d. Among those with identical
neighborhoods in the processed prefix any permutation preserves the
partial graph. Trying one initial segment of each possible length
in each class is therefore exhaustive. The residual degree test uses
the number of still available vertices. Every completed graph either
exhibits an odd-set obstruction or has a checked d-coloring.

Run python -B saturated.py after the through-nine verification.
For d=4 through 9 the contracted counts passing the odd-set tests
are 2470,194,301,8,9,0. The clique search checks respectively
3575,5781,2451,266,12,1 completions, with possible repetitions.
This proves the finite extension computationally, outside Lean.

## Order eleven at degrees nine and ten

Only the full odd set can obstruct, since a proper odd set has
size at most nine. Saturate as above. Below 5d edges the vertices
of degree below d must form a clique. The same prefix enumeration
as at order ten gives no such slack maximal cases for d=9,10.

At 5d edges enumerate the complement, with degree sum 110-10d
and minimum degree 10-d. In eleven_dense.py the sorted degree
sequences cover every labeling up to permutation. Process vertices
in this order. Future vertices with identical prefix neighborhoods
and residual degrees are interchangeable, so it suffices to select
an initial segment from each class. The residual degree bound is
the number of other vertices still unprocessed.

For each completion remove successive matchings covering all
vertices of current degree k when k colors remain. Prune above 5k
edges. The resulting colors are checked independently against every
edge. Running python -B eleven_dense.py verifies 1896 tight
completions at degree nine and 32 at ten, counting repetitions.
This finite check is outside Lean.

## Order eleven at degree eight

A proper tight odd set of size greater than one must have size
nine. Its 32 edges form K9 minus four edges. Sorting by missing
degree leaves 193 cases, all checked with two isolated vertices.
Each color misses exactly one vertex of the nine. At each vertex
the number of such colors equals its internal deficiency, enough
to assign distinct colors to all edges leaving it. These palettes
are disjoint across vertices. If the two outside vertices are
adjacent, at most seven edges leave the nine by the full-set bound
of 40, leaving a color for their edge.

Otherwise, in the absence of a proper tight set, saturation below
40 edges forces the deficient vertices to form a clique. Of 15
slack candidates four survive the nine-set test. At 40 edges
106945 of 106971 complement completions survive. All surviving
colorings passed independent verification. For a tight residual
graph each color misses one vertex, so any deficient vertex may
be missed first by permuting colors. At every recursive step
deleting i,j leaves m-d(i)-d(j)+1_{ij} edges, at most 4k in
any k-colorable graph. This justifies the additional pruning.

## Order twelve, degrees nine through eleven

Saturate at degree d. A nonsingleton tight odd set must have size
at least d+1, hence eleven. Its coloring from the order-eleven
calculation extends to the last vertex. Every color misses exactly
one vertex inside the set, so each neighbor has a missing color
and these choices are distinct. For d=11 no such tight set exists.

Without such a set the deficient vertices form a clique. Enumerate
their sorted degrees and apply saturated(12,d,low). Deleting a
minimum-degree vertex maximizes the induced eleven-set size in
edges, giving the only required odd-set test. At d=9,10,11 this
rejects 528,12,0 candidates and leaves 1823,9,1 respectively.
twelve_dense.py checks all surviving colorings independently.
When fewer than 6k edges remain, any deficient vertex misses a
color. Permute that color first, and require its matching to leave
at most 6(k-1) edges. This reduction applies at every recursion.

### Tight set with three external vertices

More generally let a tight odd set in a simple graph have a
d-coloring and exactly three vertices outside. Assume the degree
and odd-set bounds at d. Each color misses one inside vertex.
Assign all crossing edges distinct colors from their inside
endpoints' missing palettes. For each outside edge use a color
from a crossing edge at the opposite outside vertex if possible.
These choices are distinct and cause no conflict.

Let q count colors unused on the cut. If just one edge remains,
its opposite vertex has no crossing edge. Applying the odd-set
bound to the tight set plus the two endpoints gives q>=1.
If two remain, only their shared endpoint can have crossing
edges, and its degree gives q>=2. If all three remain, the cut
is empty, so q=d, sufficient for d>=3. This proves the extension
for every d>=3. In particular it handles tight nines at order
twelve for d=8 using the previous internal coloring check.

### Extension with at most d external edges

The preceding argument generalizes to any number of outside
vertices when their induced graph has at most d edges. After
assigning distinct cut colors, give each outside edge the list
of colors absent on cut edges at its endpoints. Hall's theorem
provides distinct representatives. Indeed for any nonempty
family of outside edges, the colors excluded from the union
of their lists are precisely cut colors at vertices common
to every edge in the family, since each cut color occurs once.

With no common vertex the union has size d, enough by hypothesis.
With one common vertex v the degree bound leaves at least as
many colors as the number of outside edges at v. With two
common vertices the family is a singleton by simplicity, and
the odd-set bound after adjoining the endpoints to the tight
set leaves at least one color. In particular for t outside
vertices the extension is automatic whenever t(t-1)/2 <= d.
The bound on the outside edge count concerns only induced
edges and places no extra restriction on the cut.

### Reducing to a smaller exterior graph

In the Hall argument it suffices that at most d exterior edges
remain after repeatedly deleting an exterior edge uv whose current
degrees (including cut edges) sum to at most d+1. Color the reduced
graph by Hall, then restore edges in reverse. At restoration at
most deg(u)+deg(v)-2 colors are forbidden, using degrees just after
restoration. This proof works in any deletion order.

In particular let t be the outside order and c(v) the cut degree.
When d>=2t-3 every edge with c(u)+c(v)<=d-2t+3 can be deleted
immediately. The number of other edges is at most

    floor((t-1)d/(d-2t+4))

since the sum of endpoint cut degrees over exterior edges is at
most (t-1) times the cut size, which is at most d by tightness.
Consequently d>=3t-5 suffices for extension regardless of the
outside graph. This gives a linear sufficient degree threshold
in t even when the exterior has quadratically many edges.

### Ordered exterior coloring for d >= 2t

Sort the t outside vertices by nonincreasing cut degree c_i,
starting at index 1. First color all exterior edges incident to
vertex 1 by the list Hall argument applied to just this star.
Then color remaining edges ij with 2<=i<j lexicographically.
At most j-2 earlier exterior edges meet i and i-1 meet j.
Thus it suffices that c_i+c_j <= d-i-j+2.

Write x=c_i, y=c_j. Then x>=y and ix+(j-i)y<=d. If 2i<=j,
then x+y<=d/i. At d=2j the inequality d/i <= d-i-j+2 follows
from (i-2)(j-i)>=0, and it persists for larger d. If 2i>j,
then j(x+y)<=2d. At d=2j+1 the integer bound is 4 for j>=3
and d-i-j+2>=4. Increasing d by one increases the integer
upper bound by at most one.

It remains to handle d=2j=2t and i=t-1, with x+y=4. Equality
in the cut budget forces every cut degree to equal two. For
t<=5 use the original Hall argument since binom(t,2)<=2t.
Otherwise we may complete the exterior to K_t since we only
need a coloring avoiding two distinct forbidden colors at each
vertex, with disjoint forbidden pairs. Before greedy coloring
assign edges (1,t-1) and (2,t) the same color avoiding all four
endpoints, possible since 2t>8. Greedily color all other edges
except (t-1,t) in any order. Each has at most 2t-4 adjacent
exterior edges, so to guarantee a spare color choose the order
so that every such edge has an uncolored neighbor. For example
use decreasing distance from the last edge in the line graph
after removing the two precolored edges. This graph is connected.
The last edge itself sees a repeated color, so also has a choice.
Restrict the resulting coloring to the actual exterior.

### Order twelve at degree eight

Saturate under the degree and odd-set bounds. A nonsingleton
tight odd set has order nine or eleven. Use the order-eleven
degree-eight check and the tight-nine check above for the internal
coloring, then extend over one or three vertices respectively.
Otherwise the deficient vertices form a clique. The sorted
deficient degree scan in twelve_dense.py generates 127803 cases
including repetitions. For a triple of deleted vertices the
number of edges removed is the sum of its degrees minus its
internal edges. This tests all nine-sets by comparison with 32.
Deleting a minimum-degree vertex tests the eleven-sets against 40.

Of the generated cases 27201 violate an odd-set bound and 85807
have a tight nine or eleven without violating either bound. For
the other 14795 the script constructs and independently verifies
colorings in the original labeling. A search restart permutes
vertex indices only. No case is discarded on a search budget,
and the final attempt has no budget. The finite enumeration and
the extension argument have not been formalized in Lean.

### Boundary d=2t-1

For t<=3 use the exterior Hall argument. For t>=4 follow the
ordered construction above. When j<t we have d>=2j+1, so the
same bounds apply. For j=t and 2i<=j, iz<=2j-1 for z=c_i+c_j.
This implies z+i<=j+1 by earlyBoundary. For 2i>j we have
jz<=2(2j-1), so failure requires i=j-1 and z=3 by lateBoundary.
The last two cut degrees must be 2,1 since 3(t-1)>2t-1.
The cut budget now forces every other cut degree to equal two.

In this exceptional profile replace the entire greedy procedure
by the following coloring of the complete exterior. Label vertices
0,...,t-2,t with the single cut edge at 0. Color ij by i+j modulo
2t-1. Incident colors are distinct. Reserve the following absent
colors for crossing edges, permuting color names globally to agree
with their previously assigned distinct colors.

* Reserve v-1 at v=1,...,t-2 and v+t+1 at v=0,...,t-3.
* Move color 0 from 1 to t-2 and put color t at 1 instead.
* Reserve t-2 and t-1 at t.

The initial two ranges are absent by subtraction of v modulo
2t-1, which gives labels 2t-2 and t+1 outside the vertex set.
At t-2 color 0 also requires label t+1. At 1 color t requires
label t-1, and at t the final two require 2t-3 and 2t-2.
All are absent for t>=4. The reserved colors partition the palette
with the prescribed sizes. Restriction to the actual exterior
finishes the proof. cyclic_exterior.py checks the construction
through t=200. The Lean file verifies the two numerical bounds.

### Degree 2t-2 for t at least eleven

Continue with sorted cut degrees c_1 >= ... >= c_t and d=2t-2.
There exists m in {4,6,8,10} with c_(t-m+1)+c_(t-m+2) <= m/2.
Otherwise the four disjoint pairs, starting with m=10, contribute
at least 6+5+4+3=18. Each of the first t-10 vertices contributes
at least three, contradicting the cut budget (suffixChoice).

Put h=t-m. Color edges with smaller endpoint index at most h by
the star and ordered procedure. For i>=2 and j<t the previous
earlyRow and lateRow apply since d>=2j. The lateRow equality
obstruction requires j=t-1 and i=t-2, outside this prefix.
For j=t and i>=3, put z=c_i+c_t. When 2i<=t we have iz<=d,
so i+z<=t by prefixRow. When 2i>t we have tz<=2d, giving
z<=3<=t-i. This is exactly the greedy bound.

For i=2,j=t failure forces c_2=t-1 and c_t=0 by secondStar.
Thus c_1=c_2=t-1 and all other cut degrees vanish. The edge
12 is absent by the odd-set bound on adjoining both vertices.
In this case color both stars first, each using distinct cut
colors from the other star. Their edges cannot conflict. For
h=1 only color the first star as usual.

Split the remaining m vertices into equal halves of size b=m/2.
For an edge inside a half, at most b cut colors and 2h prefix
colors are forbidden, with at most 2(b-2) further conflicts from
earlier edges within halves. This totals at most d-1, so color
these edges greedily. Every remaining edge has a list of at least

    d - b - 2h - 2(b-1) = b

available colors. The remaining graph is bipartite of maximum
degree at most b. Galvin's bipartite list edge-coloring theorem
completes the extension. The Lean file checks the numerical
reductions. The graph construction and application of the list
theorem are outside Lean.

### Constructive bipartite step

Here is the needed special case of the list theorem directly.
Index each side from 0 to b-1 and give edge ij rank (i+j) mod b.
Ranks are distinct at each endpoint. Left vertices prefer lower
ranks and right vertices higher ranks. Thus an edge of rank r
has at most r plus b-1-r preferred neighbors in total.

Take one available color and restrict to edges listing it.
Run left-proposing deferred acceptance until no unmatched left
vertex has an untried proposal. Each right vertex keeps its best
proposal so far. Every unchosen eligible edge has a preferred
chosen neighbor. Indeed either its left endpoint still has a
better match, or the proposal was rejected in favor of a better
match at the right endpoint, which can only improve thereafter.

Assign this color to the chosen matching, delete those edges and
erase the color from all lists. Each surviving edge that loses
a color loses at least one preferred neighbor. Its list size
therefore stays strictly larger than its preferred neighbor count.
Lists never become empty and each round removes an edge. This
proves termination and correctness. suffix_lists.py implements
the argument and independently checks 2000 sampled instances.

### Degree 2t-3 for t at least fourteen

Choose m=2b in {4,6,8,10,12} so the first two cut degrees of the
last m vertices sum to at most b-1. If all choices fail, the
five disjoint pairs contribute at least 6+5+4+3+2, and the first
t-12 vertices each contribute at least three. This exceeds 2t-3
(suffixMinusThree). For t>=28 one can always use m=12 by
twelveSuffix, since the first t-10 cut degrees have average at
least half the sum of the last two of those degrees.

Use the greedy prefix through h=t-m. For j<=t-2 use the old
bounds at d>=2j+1. For j=t-1 use the 2j-1 boundary argument,
whose exceptional row i=j-1 lies outside the prefix. For j=t
and i>=3 write z=c_i+c_t. If 2i<=t, iz<=2t-3 and longPrefix
gives i+z<=t-1. Otherwise tz<=2d implies z<=3, again enough.

Failure at i=2,j=t requires c_2=t-2 by twoStars. In this case
color the first two stars together before continuing the prefix.
Each star has at most t-2 edges going beyond the first two
vertices, so give them distinct colors from the other vertex's
cut palette. These cut colors occur nowhere else on the cut.
If edge 12 exists, the odd bound on adjoining both endpoints
leaves a color unused by either palette. Give it to edge 12.
This handles either possible value of c_1.

Inside each half of the suffix, at most b-1+2h+2(b-2) colors
are forbidden. After these internal edges are colored, each
cross edge retains at least d-(b-1)-2h-2(b-1)=b choices.
The constructive bipartite step finishes the coloring.

The limiting choice m=4 still leaves two vertices per half.
Here the last four cut degrees sum to at most one because their
largest two sum to at most one. For the prefix only four indices
of room are needed by longPrefix. suffix_edges constructs the
entire suffix coloring given the previously forbidden palettes,
including the within-half edges. Its tests cover all five sizes.

### A linear range of deficits

Let k>=4, t>=5k+13 and d=2t-k. Assume as before that the tight
odd set has a d-coloring and the graph obeys the degree and
odd-set bounds. The coloring extends over all t outside vertices.

Sort cut degrees as before. Reserve m=2k+6 vertices at the end,
put b=k+3 and h=t-m. The first two cut degrees of this suffix
sum to at most five: (h+2) times that sum is at most 2d and
6(h+2)>2d. After the prefix, color within the two halves greedily.
At most 5+2h+2(b-2)<d colors are blocked. Every remaining edge
retains at least d-5-2h-2(b-1)=b colors, as required.

In the ordered prefix consider ij with i>=2. If 2j<d the previous
ordered bounds suffice. Otherwise put z=c_i+c_j. For i>=3
and 2i>j, jz<=2d gives z<=4. For i>=3 and 2i<=j, iz<=d
and linearPrefix gives i+z+k<=t+2. Either way z+i+j<=d+2.
For i=2 the same inequality holds when z<=t-k. Otherwise
2c_2+(j-2)c_j<=d forces c_2>t-k by linearSecond.

When c_2>t-k handle both stars before the rest of the prefix.
If edge 12 exists choose a color outside both cut palettes by
the odd-set bound on adjoining both vertices. Let P consist of
all colors outside both palettes excluding that choice. For
star i with a_i edges to vertices beyond the first two, use
as many colors as possible from the opposite cut palette.
The excess e_i=max(0,a_i-c_(3-i)) is at most |P| by degree.
Select e_i distinct colors from P for each star, allowing reuse
between stars. Place these colors first. Each is forbidden at
at most one outer endpoint by the cut and at most one more by
the other star. Whenever e_i>0, at least a_i-e_i+1>2 edges
remain at every placement. Fill the remaining edges with the
opposite palette. These colors never conflict with the other
star or with the cut at an outer endpoint. If c_2<=t-k simply
start with the usual Hall coloring of the first star.

The argument uses the same greedy and bipartite suffix steps
as before. linearSuffix, linearPrefix and linearSecond verify the
parameter inequalities only.

### Optimizing the suffix size

For any integer s>=1 set b=k+s+1 and h=t-2b. The same extension
works under the single condition

    t > 2k + 2s + 8 + 6k/s.

Indeed this guarantees h>6 and (s+4)(h+2)>2d. The two largest
suffix cut degrees therefore sum to at most s+3. In the prefix
linearPrefix uses only t>=2k+3 and i+2k+4<=t. Both follow
from the size condition and i<=h. The cut bound is formalized
in variableSuffix using the equivalent inequality s(h-6)>6k.
At late indices with 2i>j the bound z<=4 also suffices.
linearSecond uses only t>=2k+4. For the suffix replace five by
s+3: the cross lists still have d-(s+3)-2h-2(b-1)=b colors.

The threshold is minimized at one of the integers bracketing
sqrt(3k) by differentiation. In particular s=5 gives
5t>=16k+91 (wideSuffix). The script checks the first certified
order against every possible smaller-order suffix size for
4<=k<=500. This yields a sufficient threshold 2k+O(sqrt(k)).

### Choosing the suffix after seeing the cut

Let k>=4, t>=2k+4, d=2t-k, and L=floor((t-2k-2)/2).
It suffices that L(L+9)>2d. In fact, test s=1,...,L, with
b=k+s+1. Failure means the first two degrees in the last 2b
vertices sum to at least s+4. These pairs are disjoint. Total
failure would cost at least L(L+9)/2 cut edges, impossible by
tightness. adaptiveSuffix proves this counting step for a list
of pair sums. The prefix and two-star proofs require only
t>=2k+4 and i+2k+4<=t for every prefix row. Both hold even
if the selected prefix is empty. The suffix proof uses just
the successful pair inequality. This gives an explicit sufficient
threshold t=2k+sqrt(24k)+O(1), improving the previous leading
square-root coefficient. adaptive_suffix checks the actual cut
and can also succeed below this sufficient threshold.

### Using the largest degree in each half

Keep the suffix in sorted order. For b=k+s+1, h=t-2b let
x=c_(h+1), y=c_(h+b+1). Only x+y cut colors can obstruct a
cross edge. Thus x+y<=s+3 suffices. Inside a half use the
coarser bound 2x, since 2x+2h+2(b-2)<d for k>=4. The cross
lists still have size at least b (splitPalette).

For L=floor((t-2k-2)/2), it now suffices that L(L+2)>d+1.
Indeed (h+b+1)y<=d forces y<=3 by midpoint. Failure at s
requires x>=s+1. The positions h+1 for s=1,...,L are two apart.
Each except the leftmost has a distinct preceding vertex of at
least that degree. Hence failure costs at least

    2 sum_(s=1)^L (s+1) - (L+1) = L(L+2)-1.

Equivalently apply splitCost to the list min(x,s+1), indexed by
s-1. This yields the sufficient threshold t=2k+sqrt(12k)+O(1).
The script tests sorted cuts at the new threshold and constructs
408 additional suffix colorings with different palette sizes in
the two halves.

### Disjoint accounting of both maxima

Let L=floor((t-2k-2)/2). When k+3>=3L the threshold improves
to L(L+8)>d+4. Write x_s,y_s for the first degrees of the two
halves. The last x position in sorted order is x_1 at t-2k-3.
The earliest y is y_L at t-k-L, leaving k+3-L>=2L positions
after x_1 through y_L inclusive. These positions all dominate
every y_s, so they pay twice their sum. The x positions are
two apart and each except x_L has a distinct predecessor of at
least its size. Set r_s=min(s+4,x_s+y_s). The unpaired cost at
x_L is at most L+4 after truncation, giving 2 sum r_s<=d+L+4.
Apply separatedCost in order s=1,...,L. This counts cut degrees
only once even when t is odd.

### Exact failure budget in the separated range

When k+3>=3L and t is odd, the position of x_L is two, so
even this final degree has a predecessor. The previous accounting
now gives 2 sum r_s<=d and the sufficient condition L(L+9)>d
by oddSeparatedCost. For even t the unpaired cost remains L+4.

These bounds are exact for the sorted cut-degree test alone.
List L+4 twice, L+3 twice, and so on down to two copies of five.
Remove the first entry for even t and pad to t entries with zeros.
Then x_s=s+4 and y_s=0 for every s, so all tests fail. Its sum
is L(L+9) for odd t and L(L+8)-4 for even t. extremal_cut checks
the witnesses used in the parameter scan. The obstruction concerns
the suffix selection rule only and implies no failure of coloring.

### Overlap closes the remaining parameter range

For k>=4, t>=2k+4, the parity-dependent failure cost above
decides feasibility of a failed sorted cut profile even without
the separation hypothesis. If it exceeds d every profile passes.
Otherwise it is the minimum mass of a failed profile.

Indeed if k+3<3L, any failure satisfies L(L+2)<=2t-k+1 by
splitCost. Since t<=2k+2L+3, overlapFinite implies L<=10.
These bounds leave 89 triples (k,L,t mod 2). In each triple,
enumerate all nondecreasing sequences y_1,...,y_L in {0,1,2,3}.
This suffices by midpoint and sorting. For each sequence impose
lower bounds y_s at the second-half starts and s+4-y_s at
the first-half starts. If positions coincide take the maximum.
The suffix maxima of these floors give the least nonincreasing
majorant. It fails every test even if some second-half degrees
increased. Conversely each failed profile dominates the majorant
for its own sequence. This proves completeness of failure_witness.

check_overlap compares each minimum within budget to the formula
and checks the explicit extremal profile whenever affordable.
The finite enumeration is in Python. This concerns only the
cut-degree criterion, not realizability by critical graphs.

### Four additional suffix sizes

For k>=6, t>=2k+4 and d=2t-k allow every half size b from k-2
through floor(t/2). The sufficient inequality x+y+k<=b+2
still covers the within-half and cross lists by shortPalette.
For i>=3 the prefix proof needs only i+2k<=t+4 (shortPrefix).
In the case 2i>j with 2j>=d use z<=4 and t-i>=2k-4>=k+2.
All other star and prefix arguments are unchanged.

Write L=floor((t-2k-2)/2), r=L+4. At b=k-3+j failure costs
at least j for j=1,...,r. When k>=3L+13, the interval after
the last x position through the earliest y position has length
k-L-5>=2r. The disjoint accounting therefore gives minimum cost
r(r+1), less r for even t. Two copies of each of r,...,1
with the same parity deletion attain it after padding by zeros.

Otherwise a failure also fails the old tests, so L(L+8)<=d+4.
By shortOverlap this leaves L<=9. extended_failure applies the
same monotone majorant enumeration to the r positions, requiring
x_j>=j-y_j. For 6<=k<=500 the first guaranteed order decreases
for 377 values of k. For example k=6 now reaches t=19. These
are comparisons of sufficient tests, not graph counterexamples.

### Restricting second floors to unit steps

For any obstructing cut, write u_j,v_j for its entries at -2b,-b.
Both increase weakly with j. Start y_0=0 and set
y_j=min(v_j,y_(j-1)+1). By unitFloor, u_j+y_j>=j since
u_j>=u_(j-1) and u_j+v_j>=j. The first step uses u_0=0.
Thus the envelope forced by these binary increments lies below
the original cut and still obstructs every suffix. In particular
restricting the search to these increments preserves minimum cost.

Since u_j >= v_j and u_j+v_j >= j, the left entry already
supplies at least ceil(j/2). Clip the second floor again at
floor(j/2). This preserves monotonicity since the previous floor
is at most floor((j-1)/2). The Lean lemma sortedUnitFloor combines
the two clips and forces the first second-floor value to be zero.

## A single separator before the late threshold

The late-sample test needed a batch strictly larger than p^2. An
earlier universal choice is

    t = p(p-1) + 1 = sample p          (p >= 3).

For any rates u/q > v/d with q,d <= p+1, the floors at t strictly
increase: floor(vt/d) < floor(ut/q). Thus one comparison at t decides
dominance for all later pool sizes whenever both reduced denominators
are at most p+1. This removes p-1 batches from the former threshold
p^2+1.

Suppose instead that the floors are equal to A. Put R = ut mod q and
S = vt mod d, and Delta = ud-vq >= 1. Subtracting the two division
identities gives

    Delta*t + q*S = d*R,      hence t <= Delta*t <= d*R <= d(q-1).

Since d <= p+1, this forces q >= p. With q <= p+1, only three
denominator pairs remain.

* q=p, d=p+1. The inequality gives Delta*t <= (p+1)(p-1) < 2t, so
  Delta=1. Reducing u(p+1)=vp+1 modulo p gives u=1+kp, and then
  R=ut mod p=1. Hence t <= d*R = p+1, contradicting p>=3.
* q=d=p+1. Equal denominators make Delta=(u-v)(p+1) >= p+1. Then
  (p+1)t <= d*R <= p(p+1), so t <= p, contradicting t > p.
* q=p+1, d=p. Again Delta=1 from Delta*t <= p^2 < 2t. The identity
  u*p=v(p+1)+1 gives u+1=k(p+1). Since t=(p+1)(p-2)+3, it follows
  that ut+3 is divisible by p+1. Comparing residues below p+1 forces
  R = ut mod (p+1) = p-2, so t <= p(p-2), again below t.

The boundary p=2 fails: at t=3 the rates 1/3 and 1/2 both reach
floor value one. StarGap.lean now contains the full arithmetic proof
as CliquePlan.isolated_sample. This chooses a valid isolated earlier
sample; optimality among all separator sizes is a separate Farey
question.

Run python -B star_late_checks.py. The added check tests every
Farey fraction of order p+1 for 3 <= p <= 120, four integer shifts,
and the strict improvement over p^2+1.

## Lowering the single separator again

For p >= 5 the batch

    T = (p-1)^2 + 1 = p^2 - 2p + 2 = sharpSample p

still separates all rates with denominators at most p+1. It is smaller
than sample p = p(p-1)+1 by p-1. The boundary p=4 fails at T=10: the
floors of 1/5 and 1/4 both equal 2. Python also verifies that T itself
is the first working integer batch for p=5 and p=6.

Suppose two ordered rates u/q > v/d with q,d <= p+1 had equal floors
at T, with residues R = uT mod q and S = vT mod d. The collision
identity is

    Delta*T + q*S = d*R,    Delta = ud-vq >= 1.

Since T > (p+1)(p-3), the bound T <= dR <= (p+1)(q-1) forces
q >= p-1. Also dR <= (p+1)p < 2T, so Delta=1. Hence dR = T+qS.

Only q=p-1, p, p+1 remain. The upper bounds on dR give respectively
S=0, S<2 and S<3. Each remaining value is ruled out by bounded
products with R <= q-1 and d <= p+1:

* For q=p-1, S=0 gives dR=q^2+1. If d <= q+1 then dR <= q^2;
  otherwise d=q+2. Then R <= q-2 gives dR <= q^2-4, while R=q-1
  gives dR=q^2+q-2 > q^2+1.
* For q=p, S=0 or 1 gives dR=(p-1)^2+1 or p^2-p+3. Splitting d at
  p-1 and p, then R at the nearby thresholds, leaves only products
  strictly below or strictly above the required value. The two
  inequalities are (p+1)(p-2)=p^2-p-2 > (p-1)^2+1 for p >= 5 and
  (p+1)(p-1)=p^2-1 > p^2-p+3 for p >= 5.
* For q=p+1, S in {0,1,2} gives dR=(p-1)^2+1, p^2-p+3 or p^2+4.
  Splitting d at p-1 and p and R at the adjacent integer thresholds
  again leaves every bounded product either below or above the target.

Thus no collision exists. StarGap.lean contains the arithmetic helper
lemmas and the complete proof as CliquePlan.sharp_sample. The new
Lean section was checked in a focused Init-only slice because Mathlib
is not built locally. Run python -B star_late_checks.py to check every
Farey fraction of order p+1 for 5 <= p <= 120, four integer shifts, the
p=4 failure, and the first-separator checks at p=5,6.

## Decoding with the sharper separator

For a horizon h >= 6 put p = h-1 and T = (h-2)^2+1. The theorem
sharp_sample separates every pair of rates with denominators at most
h, so their floors at T are strictly ordered. Hence a score at batch
T determines the reduced rate uniquely. Lean's new theorem
sharp_sample_unique states the equivalent cross-product conclusion:
equal scores uT/q = vT/d force u*d = v*q. Thus the decoding guard in
star_late_checks.py drops from batch > (h-1)^2 to batch >= (h-2)^2+1
for h >= 6. Smaller horizons keep the previous conservative bound.
The sharper threshold is still sufficient, not the exact minimum; the
next refinement below lowers the h=8 threshold from 37 to 31.

The Python check decodes every Farey rate at the sharper threshold with
four integer shifts for p=5 through 120. It also checks that the guard
rejects every batch below the proven threshold for h=6 through 29.
Run python -B star_late_checks.py.

## A third separator and the residue obstruction

For p >= 7 the batch

    T = (p-1)(p-2)+1 = p^2-3p+3

separates all rates with denominators at most p+1. It improves the
previous value (p-1)^2+1 by p-1. The boundary p=6 fails at T=21, and
Python verifies that T itself is the first separator at p=7,8,9.

The proof reduces a collision to the identity dR = T + qS proved by
collision_identity. First, 7 <= p gives T <= d(q-1) and T <= dR, which
forces q >= p-2, d >= p-2, and R >= p-3; also (p+1)p < 2T forces
Delta=1. Writing q=p-2+a, d=p-2+b, and R=p-3+c leaves a,b,c in
{0,1,2,3}, c<=a, and S<=5. Casting to integers turns the collision
equation into

    p*(b+c-S-2) = 3+(a-2)S-(b-2)(c-3).

The Lean lemma residue_impossible checks the 384 constant cases. Thus
no collision exists, and the theorem sharper_sample proves the
separator claim. The Python check tests p=7 through 120 with four
integer shifts and exhausts the smaller batches at p=7,8,9.

The decoding guard now uses sharper_sample for horizons h >= 8, giving
batch >= (h-2)(h-3)+1; horizons 6 and 7 retain (h-2)^2+1 and smaller
horizons keep the old bound. Run python -B star_late_checks.py.

## A fourth separator from a shifted square

For p >= 10 the batch

    T = (p-2)^2+1 = p^2-4p+5

separates all rates with denominators at most p+1, improving the
previous value by p-2. The boundary p=9 fails at T=50, and Python
verifies that T is the first separator at p=10,11,12.

The collision identity again gives dR=T+qS. For p >= 10 the bounds
T <= d(q-1) and T <= dR force q,d >= p-3 and R >= p-4. The upper
bound (p+1)p < 2T forces Delta=1. From qS=dR-T <= 5p-5 and
q >= p-3 one gets S <= 6. Writing q=p-3+a, d=p-3+b, R=p-4+c
leaves a,b,c in {0,1,2,3,4}, c<=a, and S in {0,...,6}. Casting to
integers gives

    p*(b+c-S-3) = 5+(a-3)S-(b-3)(c-4).

The Lean lemma residue_impossible2 exhausts these 875 cases. Hence
refined_sample proves the fourth separator.

The decoder uses refined_sample for horizons h >= 11, giving batch
>= (h-3)^2+1. It uses sharper_sample for h=8,9,10, sharp_sample
for h=6,7, and the old bound below that. Python checks every Farey
fraction through p=120 with four shifts and exhausts smaller batches
at p=10,11,12. Run python -B star_late_checks.py.

## A fifth separator from two shifted factors

For p >= 13 the batch

    T = (p-2)(p-3)+1 = p^2-5p+7

separates all rates with denominators at most p+1, improving the
previous value by p-2. The boundary p=12 fails at T=91, and Python
verifies that T is the first separator at p=13,14,15.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-4 and
R >= p-5. From qS=dR-T <= (p+1)p-T and q >= p-4 one gets S <= 7.
Writing q=p-4+a, d=p-4+b, R=p-5+c leaves a,b,c in {0,...,5},
c<=a, and S in {0,...,7}. Casting to integers gives

    p*(b+c-S-4) = -13-4S+aS+4c+5b-bc.

The Lean lemma residue_impossible3 exhausts these 1,728 constant cases.
Hence fifth_sample proves the fifth separator. Lean checks the new
section in a focused Init-only slice because local Mathlib is unbuilt.

The decoder uses fifth_sample for horizons h >= 14, giving batch
>= (h-3)(h-4)+1. It uses refined_sample for h=11,12,13, sharper_sample
for h=8,9,10, sharp_sample for h=6,7, and the old bound below that.
Python checks every Farey fraction through p=120 with four shifts,
the p=12 failure, and exact minimality at p=13,14,15. Run
python -B star_late_checks.py.

## A sixth separator from the shifted square again

For p >= 17 the batch

    T = (p-3)^2+1 = p^2-6p+10

separates all rates with denominators at most p+1, improving the fifth
separator by p-3. The boundary p=16 fails at T=170, and Python verifies
that T itself is the first separator at p=17,18,19.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-5 and
R >= p-6. From qS=dR-T <= (p+1)p-T and q >= p-5 one gets S <= 9.
Writing q=p-5+a, d=p-5+b, R=p-6+c leaves a,b,c in {0,...,6},
c<=a, and S in {0,...,9}. Casting to integers gives

    p*(b+c-S-5) = -20-5S+aS+5c+6b-bc.

The Lean lemma residue_impossible4 exhausts these 3,430 constant cases.
Hence sixth_sample proves the sixth separator. Lean checks the new
section in a focused Init-only slice because local Mathlib is unbuilt.

The decoder uses sixth_sample for horizons h >= 18, giving batch
>= (h-4)^2+1. It uses fifth_sample for h=14..17, refined_sample for
h=11..13, sharper_sample for h=8..10, sharp_sample for h=6,7, and the
old bound below that. Lean's `sixth_sample_unique` proves the decoding
uniqueness statement: equal scores at the sixth sample force equal
rational rates. Python checks every Farey fraction through p=120 with
four shifts, the p=16 failure, and exact minimality at p=17,18,19.
Run python -B star_late_checks.py.

## A seventh separator from two shifted factors again

For p >= 21 the batch

    T = (p-3)(p-4)+1 = p^2-7p+13

separates all rates with denominators at most p+1, improving the sixth
separator by p-3. The boundary p=20 fails at T=273, and Python verifies
that T itself is the first separator at p=21,22,23.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-6 and
R >= p-7. From qS=dR-T <= (p+1)p-T and q >= p-6 one gets S <= 10.
Writing q=p-6+a, d=p-6+b, R=p-7+c leaves a,b,c in {0,...,7},
c<=a, and S in {0,...,10}. Casting to integers gives

    p*(b+c-S-6) = -29-6S+aS+6c+7b-bc.

The Lean lemma residue_impossible5 exhausts these 5,632 constant cases.
Hence seventh_sample proves the seventh separator. Lean checks the new
section in a focused Init-only slice because local Mathlib is unbuilt.

The decoder uses seventh_sample for horizons h >= 22, giving batch
>= (h-4)(h-5)+1. It uses sixth_sample for h=18..21, fifth_sample for
h=14..17, refined_sample for h=11..13, sharper_sample for h=8..10,
sharp_sample for h=6,7, and the old bound below that. Lean's
`seventh_sample_unique` proves the decoding uniqueness statement:
equal scores at the seventh sample force equal rational rates. Python
checks every Farey fraction through p=120 with four shifts, the p=20
failure, and exact minimality at p=21,22,23. Run
python -B star_late_checks.py.

## An eighth separator from a further shifted square

For p >= 26 the batch

    T = (p-4)^2+1 = p^2-8p+17

separates all rates with denominators at most p+1, improving the seventh
separator by p-4. The boundary p=25 fails at T=442, and Python verifies
that T itself is the first separator at p=26,27,28.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-7 and
R >= p-8. From qS=dR-T <= (p+1)p-T and q >= p-7 one gets S <= 11.
Writing q=p-7+a, d=p-7+b, R=p-8+c leaves a,b,c in {0,...,8},
c<=a, and S in {0,...,11}. Casting to integers gives

    p*(b+c-S-7) = -39-7S+aS+7c+8b-bc.

The Lean lemma residue_impossible6 enforces c<=a and exhausts all
8,748 constant cases. Hence eighth_sample proves the eighth separator. Lean checks the new section
in a focused Init-only slice because local Mathlib is unbuilt.

The decoder uses eighth_sample for horizons h >= 27, giving batch
>= (h-5)^2+1. It uses seventh_sample for h=22..26, sixth_sample for
h=18..21, fifth_sample for h=14..17, refined_sample for h=11..13,
sharper_sample for h=8..10, sharp_sample for h=6,7, and the old bound
below that. Lean's `eighth_sample_unique` proves the decoding uniqueness
statement: equal scores at the eighth sample force equal rational rates.
Python checks every Farey fraction through p=120 with four shifts, the
p=25 failure, and exact minimality at p=26,27,28. Run
python -B star_late_checks.py.

## A ninth separator from two shifted factors again

For p >= 31 the batch

    T = (p-4)(p-5)+1 = p^2-9p+21

separates all rates with denominators at most p+1, improving the eighth
separator by p-4. The boundary p=30 fails at T=651, and Python verifies
that T itself is the first separator at p=31,32,33.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-8 and
R >= p-9. From qS=dR-T <= (p+1)p-T and q >= p-8 one gets S <= 12.
Writing q=p-8+a, d=p-8+b, R=p-9+c leaves a,b,c in {0,...,9},
c<=a, and S in {0,...,12}. Casting to integers gives

    p*(b+c-S-8) = -51-8S+aS+8c+9b-bc.

The Lean lemma residue_impossible7 enforces c<=a; 1,300 branches
fix b,c,S, and omega eliminates a and p. Hence ninth_sample proves the
ninth separator.
Lean checks the new section in a focused Init-only slice because local
Mathlib is unbuilt.

The decoder uses ninth_sample for horizons h >= 32, giving batch
>= (h-5)(h-6)+1. It uses eighth_sample for h=27..31, seventh_sample for
h=22..26, sixth_sample for h=18..21, fifth_sample for h=14..17,
refined_sample for h=11..13, sharper_sample for h=8..10, sharp_sample
for h=6,7, and the old bound below that. Lean's `ninth_sample_unique`
proves the decoding uniqueness statement: equal scores at the ninth
sample force equal rational rates. Python checks every Farey fraction
through p=120 with four shifts, the p=30 failure, and exact minimality
at p=31,32,33. Run python -B star_late_checks.py.

## A tenth separator from a further shifted square

For p >= 37 the batch

    T = (p-5)^2+1 = p^2-10p+26

separates all rates with denominators at most p+1, improving the ninth
separator by p-5. The boundary p=36 fails at T=962, and Python verifies
that T itself is the first separator at p=37,38,39.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-9 and
R >= p-10. From qS=dR-T <= (p+1)p-T and q >= p-9 one gets S <= 13.
Writing q=p-9+a, d=p-9+b, R=p-10+c leaves a,b,c in {0,...,10},
c<=a, and S in {0,...,13}. Casting to integers gives

    p*(b+c-S-9) = -64-9S+aS+9c+10b-bc.

The Lean lemma residue_impossible8 enforces c<=a; 1,694 branches
fix b,c,S, and omega eliminates a and p. Hence tenth_sample proves the
tenth separator. Lean checks the new section in a focused Init-only
slice because local Mathlib is unbuilt.

The decoder uses tenth_sample for horizons h >= 38, giving batch
>= (h-6)^2+1. It uses ninth_sample for h=32..37, eighth_sample for
h=27..31, seventh_sample for h=22..26, sixth_sample for h=18..21,
fifth_sample for h=14..17, refined_sample for h=11..13, sharper_sample
for h=8..10, sharp_sample for h=6,7, and the old bound below that. Lean's
`tenth_sample_unique` proves the decoding uniqueness statement: equal
scores at the tenth sample force equal rational rates. Python checks
every Farey fraction through p=120 with four shifts, the p=36 failure,
and exact minimality at p=37,38,39. Run python -B star_late_checks.py.

## An eleventh separator from two shifted factors again

For p >= 43 the batch

    T = (p-5)(p-6)+1 = p^2-11p+31

separates all rates with denominators at most p+1, improving the tenth
separator by p-5. The boundary p=42 fails at T=1333, and Python verifies
that T itself is the first separator at p=43,44,45.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-10 and
R >= p-11. From qS=dR-T <= (p+1)p-T and q >= p-10 one gets S <= 14.
Writing q=p-10+a, d=p-10+b, R=p-11+c leaves a,b,c in {0,...,11},
c<=a, and S in {0,...,14}. Casting to integers gives

    p*(b+c-S-10) = -79-10S+aS+10c+11b-bc.

The Lean lemma residue_impossible9 enforces c<=a; 2,160 branches
fix b,c,S, and omega eliminates a and p. Hence eleventh_sample proves
the eleventh separator. Lean checks the new section in a focused
Init-only slice because local Mathlib is unbuilt.

The decoder uses eleventh_sample for horizons h >= 44, giving batch
>= (h-6)(h-7)+1. It uses tenth_sample for h=38..43, ninth_sample for
h=32..37, eighth_sample for h=27..31, seventh_sample for h=22..26,
sixth_sample for h=18..21, fifth_sample for h=14..17, refined_sample
for h=11..13, sharper_sample for h=8..10, sharp_sample for h=6,7, and
the old bound below that. Lean's `eleventh_sample_unique` proves the
decoding uniqueness statement: equal scores at the eleventh sample
force equal rational rates. Python checks every Farey fraction through
p=120 with four shifts, the p=42 failure, and exact minimality at
p=43,44,45. Run python -B star_late_checks.py.

## A twelfth separator from a further shifted square

For p >= 50 the batch

    T = (p-6)^2+1 = p^2-12p+37

separates all rates with denominators at most p+1, improving the
eleventh separator by p-6. The boundary p=49 fails at T=1850, and Python
verifies that T itself is the first separator at p=50,51,52.

The collision identity again gives dR=T+qS after (p+1)p<2T forces
Delta=1. The bounds T <= d(q-1) and T <= dR force q,d >= p-11 and
R >= p-12. From qS=dR-T <= (p+1)p-T and q >= p-11 one gets S <= 15.
Writing q=p-11+a, d=p-11+b, R=p-12+c leaves a,b,c in {0,...,12},
c<=a, and S in {0,...,15}. Casting to integers gives

    p*(b+c-S-11) = -95-11S+aS+11c+12b-bc.

The Lean lemma residue_impossible10 enforces c<=a; 2,704 branches
fix b,c,S, and omega eliminates a and p. Hence twelfth_sample proves
the twelfth separator. Lean checks the new section in a focused
Init-only slice because local Mathlib is unbuilt.

The decoder uses twelfth_sample for horizons h >= 51, giving batch
>= (h-7)^2+1. It uses eleventh_sample for h=44..50, tenth_sample for
h=38..43, ninth_sample for h=32..37, eighth_sample for h=27..31,
seventh_sample for h=22..26, sixth_sample for h=18..21, fifth_sample
for h=14..17, refined_sample for h=11..13, sharper_sample for h=8..10,
sharp_sample for h=6,7, and the old bound below that. Lean's
`twelfth_sample_unique` proves the decoding uniqueness statement:
equal scores at the twelfth sample force equal rational rates. Python
checks every Farey fraction through p=120 with four shifts, the p=49
failure, and exact minimality at p=50,51,52. Run
python -B star_late_checks.py.
