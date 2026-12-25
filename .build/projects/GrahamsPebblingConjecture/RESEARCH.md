# Graham’s pebbling conjecture

For finite, nonempty, connected simple graphs, Graham asks whether

$$
\pi(G\square H)\leq \pi(G)\pi(H).
$$

A move takes two pebbles from one vertex and places one at a neighbor. A configuration must reach each prescribed target separately. The results below concern ordinary integer pebbling. **Update (2026-12-17):** a December 15, 2026 preprint by Qiyuan (Alex) Gu claims a formal counterexample with one factor (K_2), and its companion Lean development has a successful GitHub Actions build and standard-axiom audit. See the [campaign checkpoint](../../../research-campaign/graham/progress.md) for the audited source commit, CI job and precise verification scope. The results below preserve this project's prior work and describe established results as of their development; they should not be read as proving the unrestricted conjecture now holds.

## A bound for every clique factor

Write \(g=|V(G)|\) and \(p=\pi(G)\). For every \(n\geq1\), the following bound is formally verified.

$$
\pi(G\square K_n)\leq
\max\{ng,\;(n-1)(g-1)+2p-1\}.
$$

In particular, \(n\geq 2p-g\) gives the **exact** value \(ng\). If \(d=p-g\), Graham’s inequality holds as soon as \(n(d+1)\geq g+2d\). For a Class 0 graph this gives equality for every \(n\geq g\). The rooted upper bound admits the smaller parameter \(p=\pi(G,r)\) at a prescribed root \(r\). The formal statement even accepts any sufficient bound at that root.

**Proof.** Fix a target \((r,t)\) and write \(C_i(x)=C(x,i)\). Suppose a configuration cannot reach the target. With at most one pebble per vertex its size is at most \(ng-1\), since the target is empty. Otherwise choose a pair at \((x,i)\). Every column must then have a hole. Indeed, in a fully occupied column \(j\) that pair can supply a second pebble at \((x,j)\), including when \(i=j\). Follow a simple path from \(x\) to \(r\) in the column. At each step the incoming pebble joins an occupied vertex. The resulting pair at \((r,j)\) can reach the target.

Send all pairs in every other column directly to column \(t\), keeping all pebbles already there. The resulting configuration in that column is

$$
F(x)=C_t(x)+\sum_{i\ne t}\lfloor C_i(x)/2\rfloor .
$$

Failure gives \(|F|\leq p-1\). If \(o_i\) counts odd piles in column \(i\), summing the quotient and remainder at each site gives

$$
|C|+|C_t|=2|F|+\sum_{i\ne t}o_i
\leq 2(p-1)+(n-1)(g-1).
$$

This proves the bound. A pebble on every vertex except the root gives the matching order lower bound whenever the upper bound is \(ng\). In the attached 2020 paper, Proposition 2.1 gives \(ng+2p-2\) and Theorem 2.4 requires \(p>g\). The occupied-column argument controls the odd remainders separately in each column and applies also at \(p=g\). A distinct, general theorem on connectivity and diameter already gives eventual Class 0 in sufficiently connected graphs. The explicit bound here is in terms of the base graph’s pebbling number and order. [Pleanmani, 2020](https://digitalcommons.georgiasouthern.edu/tag/vol7/iss1/1/) · [Czygrinow, Hurlbert, Kierstead and Trotter](https://arxiv.org/abs/math/0406053)

## Reducing a clique counterexample

For a column \(D\), set \(b(D)=\sum_x\lfloor D(x)/2\rfloor\) and \(e(D)=\sum_x\lceil D(x)/2\rceil\). Deleting this column after transferring its pairs costs exactly \(e(D)\) pebbles. Keep the target column and every other column with \(e(D)>p\). If the initial configuration has at least \(np\) pebbles, the retained configuration has at least \(kp\) on the remaining \(k\) columns. Every move in the retained product is legal in the original one.

Take an unsolvable product configuration. No non-target column can send two pebbles to \(r\) internally. If every one of its retained non-target columns must contain at least \(a\) pairs, then

$$
(k-1)a\leq \sum_i b(C_i)\leq |F|\leq p-1.
$$

The Lean theorem `small_counterexample` constructs a smaller unsolvable configuration and proves both its size and this strict upper bound. In particular, when \(2a\geq p>0\), checking the one- and two-column products suffices for all clique orders.

## Eight-vertex Lemke graphs

For each of the three edge-minimal eight-vertex Lemke graphs \(L_i\), the calculation and reduction give

$$
\pi(L_i\square K_n)=8n\qquad(n\geq1).
$$

**Verification status.** Lean certifies the reduction for arbitrary graphs. Exact Python coverage verifies its graph-specific hypotheses and the two-column case. A separate proof through BoxProduct.lean and box_generate.py now certifies the all-clique theorem in Lean for all three graphs, including its finite premises. The first graph’s all-clique result was previously proved by Gao and Yin. Kenter, Skipper and Wilson certify clique orders 8 and 12 for all three and discuss the arbitrary-order question. The order bounds and computational coverage here do not establish publication priority. [Gao and Yin](https://doi.org/10.1016/j.disc.2016.09.004) · [Kenter, Skipper and Wilson, Proposition 13 and §5.4](https://arxiv.org/pdf/1905.08683)

To enumerate the relevant columns, suppose \(e(D)>8\). Choose nonnegative \(u_x\leq\lceil D(x)/2\rceil\) with \(\sum u_x=9\). Then \(D\) contains the configuration \(B(x)=\max(0,2u_x-1)\). Reachability is monotone under adding pebbles. It therefore suffices to check exactly \(\binom{16}{7}=11,440\) minimal profiles per target. The check uses the edge labelings from the published authors’ implementation. [Pulaj, Wood and Yerger, graph data](https://github.com/KenanWood/Bilevel-Programming-for-Pebbling-Numbers/blob/af7e35c4829a3b1cd78892152c9ba803b3003bd1/pebbling_number_bilevel.py)

| Graph | Target, one-based | Minimal profile failing to deliver two | Pairs |
|---|---:|---|---:|
| \(L_0\) | 2 | (0, 0, 0, 1, 9, 1, 1, 1) | 4 |
| \(L_1\) | 1 | (0, 0, 1, 9, 1, 0, 1, 1) | 4 |
| \(L_2\) | 1 | (0, 0, 1, 9, 1, 0, 1, 1) | 4 |
| \(L_2\) | 2 | (0, 0, 0, 1, 1, 1, 1, 9) | 4 |

All other root/profile pairs deliver two pebbles. Thus an exceptional column has at least four pairs and \(p=8\) implies \(k\leq2\). For the two-column case the non-target column either costs at most eight to delete, delivers a pair internally, or contains one of the listed profiles. Each profile uses 13 pebbles. At size 16 the other three can be placed anywhere, including in the donor. The exact checker reaches the target in all \(\binom{18}{3}=816\) extensions of each profile. Layer interchange covers either choice of target column. Monotonicity covers larger initial sizes. The one-column case was checked on all \(\binom{15}{7}\) size-eight configurations at each root.

Across the three graphs this accounts for 154,440 base root/placement pairs, 274,560 minimal root/profile pairs, and 3,264 prism extensions. The search performs integer moves on the supplied edges. It first tries a shortest-path tree. If this fails it considers every legal move, including moves away from the root. Each move lowers total size, so the recursion terminates. The only numerical rejection uses the nonincreasing potential \(\sum_v C(v)2^{-d(v,r)}\), scaled to integers.

Cusack, Green, Bekmetjev and Powers classify all 22 eight-vertex Lemke graphs, each containing one of these three as a spanning subgraph. Adding edges preserves every legal solution, and the product still has \(8n\) vertices. Hence the same equality follows for all 22 using that published classification. With Chung’s clique theorem for graphs satisfying the two-pebbling property and the absence of smaller Lemke graphs, Graham’s inequality follows for every connected factor on at most eight vertices paired with a clique. [Cusack, Green, Bekmetjev and Powers](https://cusack.hope.edu/Papers/Graph%20Pebbling%20Algorithms.pdf) · [Chung, *Pebbling in hypercubes*](https://doi.org/10.1137/0402041)

## Nine-vertex Lemke graphs

The exact-size argument sharpens the reduction to

$$
(k-1)(a+1)\le p
$$

for a smallest counterexample on a clique of order \(k\). Trim the configuration to \(kp\) pebbles. A non-target column costing at most \(p\) could then be deleted after transferring its pairs, since the retained size would be at least \((k-1)p\). Hence all \(k-1\) donor columns cost at least \(p+1\). The fully compressed column has at most \(kp-(k-1)(p+1)=p-(k-1)\) pebbles and contains the contributions of at least \((k-1)a\) donor pairs. This gives the inequality. In particular, \(p<2(a+1)\) reduces all clique orders to one and two. Here the first bound's hypothesis \(2a\ge p\) would miss the case \(p=9,a=4\).

The exact computation covers all 306 nine-vertex Lemke graphs in the published classification. Each input row records a one-based line number and its original graph6 string, followed by the representative and a spanning bijection. The verifier checks every embedded representative edge against its containing graph. The 19 representatives all have pebbling number 9, and every exceptional donor has at least four pairs. The verifier checks 4,157,010 base root/placement pairs, 7,482,618 minimal root/profile pairs and 514,710 two-column extensions of the 86 exceptional root/profile pairs. Each checked representative thus has \(\pi(G\square K_n)=9n\) for every \(n\ge1\). Spanning monotonicity and the order lower bound give the same equality on all 306. By Chung's clique theorem for graphs with the two-pebbling property, the result for all classified exceptions proves Graham's bound for every connected graph of at most nine vertices paired with any clique. [Catalogue index](https://algoraph.hope.edu/?page=data) · [McKay's graph6 data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) · [Cusack, Green, Bekmetjev and Powers, §6](https://cusack.hope.edu/Papers/Graph%20Pebbling%20Algorithms.pdf)

The graph-specific coverage is exact Python verification. Lean certifies the general reduction in `Minimal.lean`. A cold finite run took 220.81 seconds and recorded 171 new root certificates plus one aggregate validation. The full project gate took 57.58 seconds, compiled all six modules without warnings and found only the three standard axioms across 23 named results. It reused the nine-vertex aggregate certificate, saving 220.64 seconds, and rechecked the 25 affected eight-vertex entries after the finite-check arithmetic changed. The project verifier checks the extracted catalogue against the SHA-256 of the 306 source rows and checks each bijection directly using the standard library.

## Products with a dense second factor

Let \(H\) have \(n\) vertices, write \(N[t]\) for a closed neighborhood, and put \(m_t=\min_i |N[t]\cap N[i]|\). Let \(p\) and \(q\) suffice to place one and two pebbles respectively at \(r\) in \(G\). Every configuration with at least \(n|V(G)|\) pebbles solves the target \((r,t)\) if

$$
m_t^2>2\bigl[(p-1)+(|N[t]|-1)(q-1)\bigr].
$$

**Proof.** If a placement of that size fails, the target is empty and some pile contains a pair. Suppose this pair lies in layer \(i\). Every layer \(j\in N[i]\cap N[t]\) must have a hole. A fully occupied such layer admits a transfer from the pair, a walk to \(r\) through occupied vertices of \(G\), and a final move to the target. Thus at least \(m_t\) sites are empty. If \(B\) is the total number of disjoint pairs in the initial piles, its total size is \(2B\) plus the number of odd piles. Every empty site subtracts at least one from the maximum possible number of odd piles. Hence \(m_t\le 2B\).

Write \(b_i\) for the disjoint pairs in layer \(i\). For each \(j\in N[t]\), the pairs in all layers \(i\in N[j]\) can supply \(\sum_{i\in N[j]} b_i\) pebbles in layer \(j\). If \(j=t\), that sum is at most \(p-1\). At another neighbor it is at most \(q-1\), since two pebbles at \((r,j)\) reach the target. Summing these inequalities counts \(b_i\) exactly \(|N[t]\cap N[i]|\) times. It follows that \(m_tB\le(p-1)+(|N[t]|-1)(q-1)\), which contradicts the displayed criterion.

If \(d\ge1\) and every vertex of \(H\) has at most \(d\) nonneighbors other than itself, the product has **exact** pebbling number \(n|V(G)|\) whenever \(n\ge3d+2(q-1)\), with uniform \(p=\pi(G)\le q\). Indeed, for \(s=|N[t]|\) one has \(m_t\ge s-d\) and \(s\ge 2d+2(q-1)\) at this threshold. Substituting \(s=2d+2(q-1)+e\) leaves a strictly positive margin of \(d^2+2(q-p)+e(2d+2(q-1)+e)\). Two disjoint subconfigurations of size \(p\) give \(q=2p\). In particular **deleting any matching from a clique still gives exact product order for \(n\ge4\pi(G)+1\)**. The common-neighborhood criterion often gives a better bound when the actual neighborhoods are known. Czygrinow and Hurlbert also prove eventual Class 0 for products of two high-minimum-degree graphs. The bound here allows any connected first factor and uses its rooted pebbling demands. [Czygrinow and Hurlbert, Theorem 7](https://arxiv.org/pdf/math/0406156)

## Configurations of large support on Lemke products

On each of the six products \(L_i\square L_j\) with \(0\le i\le j\le2\), every 64-pebble placement with at least **57 occupied sites** reaches every target. On the original square \(L_0\square L_0\), the threshold improves to **52 occupied sites**. Spanning edge inclusion extends the 57-site statement to every pair of the 22 eight-vertex Lemke graphs and the 52-site statement to pairs containing the original Lemke graph as a spanning subgraph in both factors. Interchanging the factors covers both orders.

For an empty target \(r\), remove all other empty vertices. If the resulting graph is connected, any pair can reach \(r\) along a simple path whose other vertices are occupied. For at most five deletions, a disconnected survivor has one isolated vertex \(x\) and one large component. There is a removed neighbor \(z\) of \(x\) such that adding \(z\) to the large component gives a 2-connected graph.

- If \(r\ne x\), any pair in the large component already reaches \(r\). Otherwise all excess pebbles are piled on \(x\). The separating set has size at least four, so the pile has at least six pebbles. Four suffice to send a pebble through \(z\) and start an occupied path to \(r\).
- If \(r=x\), the large component has at least five pebbles in excess of one per occupied site. Choose two piles with at least two pebbles, or one pile with at least four. The fan lemma or the two-path case of Menger's theorem gives two routes to \(z\) that share no internal vertices. Each sends one pebble to \(z\), which can then send one to \(r\). [Diestel, *Graph Theory*, §3.3](https://www.cs.unibo.it/babaoglu/courses/cas00-01/tutorials/GraphTheory.pdf#page=59)

The Python verifier checked **49,821,798** vertex-deletion sets and found 2,037 separating sets across the six products. The surviving intact rows and columns form a connected subgraph. A vertex outside the eligible rows and columns either lies in this connected subgraph or has a surviving neighbor in it. This localizes propagation to a small set without reducing the deletion-set coverage. For each separating set, the verifier checks the relay by testing connectivity after each possible single deletion in the augmented component. The finite check took 76.94 seconds, with six product certificates and one aggregate validation. Lean checks the legal-move routing, including the case where two paths have the same source, in `Support.lean`. The graph-specific deletion sets are checked in Python. The full gate passed in 52.44 seconds, auditing 27 results in seven modules without warnings or extra axioms. It reused the nine-vertex and support aggregate certificates, saving 296.95 seconds of estimated computation.

With exactly six deletions, every disconnected survivor has component sizes \((1,57)\), \((2,56)\), or \((1,1,56)\). For each small component the verifier finds a removed neighbor \(z\) whose addition to the large component, possibly with one vertex \(w\) omitted, yields a 2-connected graph. When there are two isolated vertices they have a shared removed neighbor.

- For a target in the large component, any pair there suffices. If all seven excess pebbles are in small components, some isolated vertex has at least four pebbles, or the sites of a detached edge together hold nine. On an edge, eight suffice to gather four at the endpoint with access to \(z\). Use the four pebbles to send one through \(z\) into the large component and along an occupied path to the target.
- For a target in a small component, a pair on the other vertex of its edge already solves. Otherwise such a vertex supplies its singleton for the last leg if \(z\) is adjacent to it instead of the target. A second isolated vertex holding at least four pebbles can send one to the target along the two edges through their common removed neighbor. In the remaining cases the large component has at least five excess pebbles.
- Three excess pebbles in the 2-connected part suffice for the two-path argument. If that part has zero excess, the omitted vertex has at least six pebbles. It sends three to an occupied neighbor in the 2-connected part, making a pile of four. If the part has one or two excess pebbles, the omitted vertex has at least four. It sends two to such a neighbor, either strengthening an existing pair there to four or creating a second pair.

For six deletions the verifier generates cuts from the boundaries of connected sets. Every component off the intact rows and columns lies in a box of rows and columns whose closed neighborhoods are entirely touched by the deletions. The code enumerates every nonempty subset of the maximal such boxes and checks every size-six superset of its boundary that leaves the component intact. This covers all separators, including those formed by enlarging a smaller cut. The check found **59,890** separators from 921,615 distinct candidate subsets, with 16 of the 59,906 relay checks requiring an omission. The exact run took 22.67 seconds. The cumulative gate audited 30 Lean results in seven modules in 45.36 seconds without warnings or extra axioms and reused three exact Python aggregate certificates, saving an estimated 319.06 seconds. The eight-vertex clique verifier now has its own module so adding independent checks to the entry point does not invalidate its cached certificates.

For seven deletions on the original square, the connected-set search found **150,961** separators. It covered every connected subset of each eligible box that could have a boundary of size seven or less by growing from singleton vertices. When a partial subset has more than seven neighbors outside its box, every extension within that box keeps those outside neighbors in its boundary. The verifier uses this necessary condition to prune. It found component sizes \((1,56)\), \((2,55)\), \((1,1,55)\), and \((3,54)\). Every detached vertex has a two-edge route through the cut to the large component, and each detached component has a relay making the whole large component with that relay 2-connected. The finite run checked 151,085 relays and 151,317 detached-vertex routes in 48.64 seconds. The cumulative Lean gate passed in 90.61 seconds with 42 audited results in nine modules, zero warnings and only the standard axioms.

There are eight excess pebbles when the support size is 56. If all are outside the large component, one of at most three detached sites has at least four, enough to cross its relay when the target is in the large component. If the target is in a detached component, a three-vertex component can solve with four pebbles internally because it contains a spanning path on three vertices. Otherwise it has at most one excess pebble. In the case of two detached singletons, four pebbles on the non-target singleton reach the target through their shared removed neighbor. Hence a still unsolved target in a detached component always leaves at least six excess pebbles in the large component, more than the three needed for the two-path routing argument. The resulting pair at the relay starts an occupied path inside the detached component with the target as endpoint.

For eight deletions, every row or column with at most one deletion is connected. The verifier checks connectivity of the factor after any single deletion. At least four such rows and four such columns remain, and missing row–column intersections form a matching. The union of these connected rows and columns therefore belongs to one component. A detached component must lie entirely in rows and columns with at least two deletions. If there are \(a\) such rows, at most \(8-2a\) deletions lie outside them, which bounds the permanent outside neighbors during the connected-set search. The column bound works the same way.

The exact search normalizes one detached component by graph automorphisms. It then enumerates all extra deletions up to the subgroup that fixes that component. Across 31 component orbits it checks 131,972 witness cuts. The small components have total order at most four, each detached vertex has a two-edge route into the large component, and the two detached singletons, if present, share a deleted neighbor. There is a relay from each detached component to a 2-connected subgraph obtained by including that relay in the large component and omitting at most one vertex. Only 68 relay checks require an omission. The exact run took 60.24 seconds.

For a target in the large component, a pair there suffices. Otherwise the nine excess pebbles are on at most four detached sites, so one has at least four pebbles and can reach the large component by its two-edge route. For a target in a detached component, any pair already in that component can send one along an occupied path to the target. A second detached singleton has at most three pebbles in an unsolved placement because four would solve through the common deleted neighbor. Thus at least seven excess pebbles lie in the large component. If the chosen 2-connected subgraph has fewer than three excess pebbles, the one omitted vertex has at least six pebbles and can send three to a neighbor in the subgraph. The resulting excess supplies the two paths to the relay. Lean checks the three-pebble transfer, the three-excess condition for the path sources, and an independent packet meeting rule for the lower-support search.

For nine deletions, the light rows and columns still form a connected subgraph. The exact search normalizes a detached component and then orders the rows and columns of the extra deletions within interchangeable groups of twins that preserve the component and its boundary. A lexicographically largest image of the extra-deletion bit mask satisfies both orderings, so the restriction retains a witness whenever the original cut separates the component. The search checked 1,579,775 cut witnesses across 43 component orbits. The possible multisets of detached component orders are \((1),(1,1),(2),(3),(1,2),(1,1,1),(4)\). Each detached site still has a two-edge route into the large component, which settles targets there by the same pigeonhole argument with ten excess pebbles.

For a detached target, its own component has no excess in an unsolved placement. When another detached component shares a deleted neighbor with it, a singleton there has at most two excess pebbles and a detached edge has at most five. Four pebbles at the singleton or eight on the edge would deliver through the shared neighbor. Thus the large component holds at least five excess pebbles in these cases. The checker finds a relay and a 2-connected core after omitting at most two directly attached vertices of the large component. Each omitted pile of size \(c\) sends \(\lfloor c/2\rfloor\) pebbles to the core, preserving the core singletons. Since \(2\lfloor c/2\rfloor\ge c-1\), if the core starts with at most two excess pebbles then the outside supply brings its total to at least three. Lean proves this transfer as `feed_core_excess`.

The remaining cuts have two isolated vertices with no shared neighbor. The checker verifies a relay with the entire large component as its core and a deleted neighbor of the other singleton adjacent to at least two sites in that core. If the large component starts with fewer than three excess pebbles, the other singleton has at least nine pebbles. Eight send four to its deleted neighbor, which sends two pebbles to each of two occupied sites. Lean checks this split as `eight_pebbles_split`. The two-path argument then reaches the target.

For ten deletions, the light-row argument still applies. The detached-region census allows at most four detached sites. If one site had no two-edge escape into the large component, the cut would contain the detached region's boundary and every possible exit beyond its neighbors in that boundary. The smallest such set has 13 vertices. Consequently a target in the large component is reachable, since eleven excess pebbles on at most four detached sites force a pile of at least four. Lean proves this implication in `small_fringe_solves_core`.

For a target in a detached component, choose a relay and a 2-connected core in the large component plus the relay. With the entire large component as core and at most one additional detached site, the core can acquire three excess pebbles. An outside pile of size \(c\) can contribute \(\lfloor c/4\rfloor\) entries, and leaves at most \(4\lfloor c/4\rfloor+2\) initial excess. With at most two excess after the transfer, this bounds the initial excess by ten.

For the other cuts, the checker builds a forest of paths toward the core, excluding the target component. Sweep the forest toward the core by sending all pairs at each non-core vertex. Give each vertex integer weight at least one, with each parent weighing at least twice its children. The outgoing costs cancel against the incoming weights. Relative to a baseline of one pebble at each occupied vertex, only initially empty vertices can withhold a positive residue. If the sweep leaves at most two excess on the core, the original excess is at most twice the largest core weight plus the weights of the empty vertices used in the forest. Lean proves the weighted sum inequality in `weighted_pebble_balance`. If this bound permits eleven excess, the exact checker enumerates the remaining outside profiles. It verifies that the stock can either supply enough pebbles to the core or place a pebble anywhere in the target component, where occupied singletons carry it to the target. A collapsed receiving component is treated as a sink in this search, so every accepted batch expands to legal moves on the original graph.

The ten-cut check covers **11,673,150** cut witnesses across 71 detached-target component orbits. The ordinary forest bounds and the full-core shortcut leave 984 outside profiles across 140 cuts. The full gate uses an integer bit-set checker for the full-core shortcut on the five smallest-boundary orbits, compares its positive answers to the Python low-link check at regular intervals, and handles every other case in exact Python. The Python-only entry point can replay all orbits without the accelerator.

At eleven deletions, there are 516 possible detached components and 323 region orbits. A relay is blocked exactly when every neighbor it has outside the detached region is deleted. The exact checker generates unions of those mandatory deletion masks and verifies a cover of the entire detached region by at most four unblocked relays in each of the 549 closure cases. If no pebble reaches the large component, each chosen relay receives at most one pebble from its assigned sources. The assigned piles can therefore hold at most eight excess pebbles in total, compared with the twelve excess pebbles available at support 52.

For detached targets the eleven-cut verifier checks 77,453,369 witnesses across 123 component orbits. The bit-set check finds a full biconnected relay with at most one other detached site in 76,814,141 cases. Exact Python checks the remaining 639,228 using the forest argument and the small outside move search. The forest tests leave 23,466 profiles over 3,019 cuts. They are tested with eleven excess pebbles, since the twelfth excess pebble may be reserved. Every detached donor has a two-edge exit by the relay-cover check at eleven deletions. Two independent orders of the deletion enumeration produced the same counts. The retained verifier visits rows in decreasing order and compares twin columns as soon as their first differing row is fixed.

The same large-component argument applies at supports 51 and 50. With twelve or thirteen deletions there are at least two light rows and two light columns. Their missing intersections are a matching. If there are just two lines of each type, the heavy rows account for at least twelve deletions, so at most one intersection can be missing and the light lines still meet in a connected pattern. The checker finds 1,390 relay closures at support 51 and 3,618 at support 50. The covers leave one cut with five outside profiles at support 51, and 51 cuts with 69 profiles at support 50. Exact move search delivers to the large component in each remaining profile.

For a detached target at support 51, the usual routing starts with a biconnected block containing an empty neighbor of the target component. Keep the occupied vertices of the block as the core. A depth-two forest brings stock into the core if each remaining occupied vertex reaches the core directly, through an occupied neighbor, or through one of two deleted vertices. Assign weight four on the core, two at intermediate sites, and one at leaves. A sweep from leaves toward the core charges no residue to occupied sites. At most two empty intermediate sites each retain at most one pebble of weight two. If the core ends with at most two excess pebbles, the placement therefore started with at most \(4\cdot2+2\cdot2=12\) excess outside the target component. The threshold is 13. A pair initially inside the occupied target component already reaches the target. Lean checks the weighted bound in `shallow_relay_budget`.

One cut at \((2,2)\) has just one occupied neighbor beyond each of the four deleted neighbors of the target. The 51 occupied vertices outside the target form a 3-connected graph, checked by deleting each vertex and checking biconnectivity. In a 3-connected occupied graph, five excess pebbles suffice to put four at any endpoint \(u\). Reserve \(C(u)\), reducing the number of required deliveries to \(k=4-C(u)\le3\). For \(k>0\), there are at least \(k\) pairs outside \(u\). Give any vertex \(v\ne u\) at most \(q_v=\lfloor C(v)/2\rfloor\) source packets, one transit slot, and a combined source and transit capacity of \(\max(1,q_v)\). In the corresponding flow network, the edges connecting successive vertices have capacity \(k\). A cut of capacity below \(k\) can affect the internal arcs of at most \(k-1\) vertices. The other vertices still connect to \(u\). A donor whose inlet is cut can start its own route through a surviving neighbor. To block every donor the cut must therefore pay at least \(q_v\) at each donor's source or outlet arc, which costs at least \(k\). An integral flow yields the required paths. Each path spends a pair at its start and one pebble at each intermediate vertex, so the vertex capacities certify legal parallel routes. Lean checks the stock combination in `occupied_routes_deliver_four`. Four pebbles at the chosen endpoint then cross the deleted neighbor to the target.

The twelve-cut census checks 464,690,710 witnesses over 246 detached-component orbits. The native bit-set rules handle 464,690,640 of them. Python resolves the remaining 70 cuts, including 10,404 outside profiles across 69 cuts and the 3-connected component at \((2,2)\). Together with the large-component checks, this proves support 51 at every root.

The thirteen-cut check proves support 50 at every root. It checks 2,527,943,286 witnesses across 566 detached-component orbits and sends 1,292 exceptional cuts to the exact Python fallback. The fallback visits 100,457 outside profiles over 1,248 of those cuts. Some relay endpoints at \((2,2)\) survive within a 3-connected subgraph after trimming peripheral pieces from the occupied component. When each omitted vertex has an edge into that subgraph, sending all its pairs leaves at least half the initial excess on the subgraph. Lean verifies the transfer at any requested excess in `feed_core_excess_at_least`. The wider-cut checker can replay the census by cut size, by component representative or by root.

When the target component is the only one detached, we can narrow the census before trying stock profiles. Restore a possible relay \(z\). If it has at least two neighbors in the large component, it belongs to a unique biconnected block of the augmented large component. Any occupied vertex outside the block is in a lobe attached at one articulation vertex. If all such vertices are within two occupied edges of their attachments, they can send excess into the block with no empty relay in the feeding forest. Otherwise remove the articulation vertex as well as restoring \(z\). The resulting cut has the original size. A smaller component of this modified cut either contains the target component and \(z\), or contains a donor at distance at least three from its attachment. The known component boundaries supply necessary hole sets for both cases. A relay with at most one neighbor in the large component also forces holes. A failure must satisfy one of these conditions at every relay, so a union of necessary hole sets covers each case left by the block and forest argument.

At support 49 there is still a component containing all light lines. If there is only one light line in either direction, all fourteen deletions occur in the seven heavy lines in that direction, so the light line is intact. If there are two light lines in each direction and two missing intersections, the remaining deletions form a 6-by-6 array with exactly two holes in each heavy line. For the two light columns, the factor check finds a third column that belongs to no two-vertex separator of that pair. This column is heavy. Any heavy row with a hole in that column connects the two light columns through its remaining vertices. The other light-line intersection graphs are connected directly.

The heavy-box generator charges two deletions to each heavy line and checks the required holes along the connected-subset search. It adds disjoint components from each symmetry orbit and tests their joint boundaries. The support-49 check uses 7,069 component candidates, 9,974 relay closures, and 552 exact outside profiles.

For detached targets at support 49, the census over component boundaries of size at least seven is complete. It handles 1,213 component orbits. The boundaries of size seven alone account for 124,133,110 witnesses and 920 outside profiles. The remaining components with smaller boundaries consist of ten singleton and two edge orbits.

For the small boundaries, the checker fixes a collection of other detached components and takes the union of their boundaries with the target boundary. If this union leaves at most three holes free, it completes the cut directly. Every large union has an inclusion-minimal subcollection with that property, and every proper subcollection has more than three holes free. Thus the search reaches an orbit representative of such a subcollection in any component order. When the full union leaves more than three holes free, the checker uses it to derive additional necessary holes. Restore a relay of the target and consider its occupied block. A donor in another detached component can enter that block in two steps if an empty neighbor of the donor has a neighbor in the block. At support 49, three such empty intermediate sites are affordable since \(4\cdot2+2\cdot3=14<15\). For each candidate cover by three or fewer relays, a failure must block one of those relays. Every site that could connect a blocked relay to the core is either deleted or in a lobe separated from the restored relay by an articulation vertex. The same fixed-size cut catalog provides the boundaries of those lobes. Intersecting the necessary hole families for all possible exits of the target gives the remaining cuts.

For a fixed forest that feeds a core, the subtree computation retains a maximum initial excess for each possible number of packets sent. If a site receives \(i\) packets and sends \(j\), its initial stock is at most \(2j+1-i\), also capped by the cost of a direct route to the target component. Combining child tables by their packet counts gives an integer upper bound on the excess when the sweep fails to supply the core. This resolves the cut `0x20102000203ad46` at \((2,2)\). A 36-site 3-connected core can reach a neighbor of the target and the forest can retain at most ten excess while leaving fewer than five in that core. There are fifteen excess at this support. Lean verifies the stock caps and the local balance in `ForestStocks.lean`.

The shape checker resolves the isolated target at \((1,1)\) with fourteen deletions. Across 224 component patterns it checks 284,408 cut witnesses, with 73 cases resolved by the subtree computation and 10,708 explicit profiles in the fallback. The isolated targets at \((1,2)\) and \((2,2)\) require 612,411 and 374,249 witnesses, respectively. The reserve-aware checker resolves the isolated targets at \((1,4)\) and \((2,4)\) using 563,526 and 564,703 witnesses. It replays 393 and 439 outside profiles for these two targets. The edge checks and the other boundary certificates complete **support 49 at all 21 root orbits**.

Reserve-aware stock bounds use a simple path to the target component. If the next site needs \(n\) pebbles and starts with a reserved singleton, the preceding site needs \(2(n-1)\). At a hole it needs \(2n\). The terminal needs one new pebble. These prices are nondecreasing backwards along a path, so the verifier computes minimum costs by a priority-queue search, recording the corresponding paths. The stock-profile fallback uses these caps and independently funded deliveries to the core. It enumerates only profiles with too few direct packets, then checks the forest sweep and the exact move search. Lean verifies the edge step in `packets_with_receiver_reserve`.

At support 48, two light lines can lie in different components. For each pair of light lines and each choice of their at most one hole, split every other vertex into an inlet and outlet joined by a unit-capacity arc. Remaining vertices of the two lines are fixed on opposite sides and cannot be removed. An integral flow of value larger than the budget excludes that pair of light lines. When the value equals the budget, all feasible cuts are minimum cuts. Their source sides are exactly the sets closed under the residual arcs, which the verifier enumerates. Lean proves the cut identity and this equality criterion in `flow_cut_identity` and `residual_cut_saturation`. Python finds 528 exceptional cuts in 128 symmetry orbits and checks all targets in them, including 56,628 exact outside profiles.

The support-48 placements with connected light lines have 17,568 heavy-box component candidates and 28,497 relay closures. The exact check handles 28,101 outside profiles and resolves every target in the large component. Ordinary detached targets at supports 48 and 49 still require separate coverage.

The support-48 detached-component census is complete for boundaries of size at least seven. The 2,758 component orbits at boundary ten or greater require 11,401,694 cut witnesses and 765 outside profiles. The twelve orbits at boundary nine require 29,339,203 witnesses and 295 profiles. The twelve orbits at boundary eight require 187,299,830 witnesses and 47,824 profiles. The seven orbits at boundary seven require 683,083,176 witnesses and 17,929 profiles. The two boundary-six edge orbits are also checked. The reserve templates additionally cover the isolated targets \((1,5)\), \((2,3)\), \((2,5)\), and \((4,4)\), with 3,581,198 cut witnesses and 16,131 outside profiles across these four root orbits. Together with the independent \((1,3)\) and \((1,1)\) checks, this brings support 48 to seventeen root orbits.

The cut `0x430101014043ea` at \((1,1)\) requires two successive empty relays. Each neighbor of the target has only one occupied neighbor. A four-connected core of 34 vertices has at least four neighbors at the first relay. With seven excess in the core, the occupied stocks contain at least four pairs. In the vertex-split network, use capacity one for a vertex with one pebble and capacity \(\lfloor C(v)/2\rfloor\) for other vertices. A cut of capacity below four would remove at most three occupied vertices. Every remaining donor would still reach the relay, so the cut would also have to pay for all its source arcs. Together with the capacities of any removed donors this costs at least four. Thus four packets can reach the first relay. It sends two pebbles to the second relay, which sends one to the target. The stock forest bounds the excess by 13 if it leaves fewer than seven excess in the core. Support 48 has sixteen excess. Lean verifies the packet replay in `occupied_routes_deliver_four` and the final moves in `four_packets_cross_two_relays`.

In the cut `0x1430100010443ea`, both \((2,3)\) and \((3,2)\) can send to the same empty relay \((2,2)\). If they each hold four pebbles, they supply the four needed to cross the two empty relays. Any unsolved placement therefore has at most three at one of those donors. Imposing either stock cap reduces the forest bound to fifteen, below the sixteen excess available. The extended routing check covers all 592 isolated-target templates at \((1,1)\) with fifteen deletions. It checks 1,628,122 cut witnesses and 583 explicit outside profiles.

The subsequent checks cover the isolated targets \((1,2)\), \((1,4)\), and \((2,4)\) at support 48. They use 2,105,983, 2,042,332, and 2,163,955 cut witnesses respectively. At \((1,2)\) the two-relay rule handles 114 witnesses. The last isolated target, \((2,2)\), clears 595 templates, 1,786,309 cut witnesses, and 44,644 outside profiles. A second exact cut replay agrees, and Lean accepts a separate 4,850,869-step LRAT certificate for the same isolated target. **Support 48 is verified at all 21 root orbits.**

The isolated-target SAT certificate allows a neighbor to fund four pebbles at a site while retaining one pebble at the donor. This preserves the occupied sites used by subsequent delivery paths, as Lean checks in `transfer_preserves_occupied`. If the augmented pile can reach an empty target relay by two internally disjoint occupied paths, it supplies both pebbles needed to cross. A single such path suffices at an occupied relay. The clauses encode a vertex separator for each augmented site. The exporter reproduces the 1,135,866-clause formula with `fiber_projection_cnf.py 9 48 17 output.cnf --support-upper 48 --count-excess --layered-paths --side-supply --relay-capacity --upgrade-separators --isolated-target`.

At \((1,3)\) and its transpose the detached-target checks for supports 49 and 48 are also complete. They checked 426 component orbits with fourteen deletions and 1,224 with fifteen. They used 95,599,975 and 482,825,116 cut witnesses, respectively. The exact fallback checked 4,366 outside profiles with fourteen deletions and 113,898 with fifteen.

At support 47, sixteen deletions can leave exactly two holes on every row and column. The original factor has three two-vertex separators in zero-based labels, \(\{0,2\}\), \(\{1,6\}\), and \(\{2,6\}\). Each separates a lobe contained in \(\{0,1\}\). None uses a vertex of the star \(\{3,4,5,7\}\), and vertex 6 is adjacent to that whole star. Lean checks these factor facts by exact finite reachability.

If every line has two holes, the star coordinates account for eight holes in each direction, so at least four surviving rows and four surviving columns are connected. Their intersection graph is connected unless it is two disjoint 2-by-2 blocks. In that case the four connected rows and columns have exactly the star coordinates. Row 6 still meets all four connected rows at some surviving column outside the star. Thus the connected rows and columns always belong to the same component. If a connected row has a star coordinate, every surviving vertex outside that component lies in a disconnected column and has row coordinate 0 or 1. The transposed argument applies when a connected column has a star coordinate. If neither occurs, the entire star-by-star rectangle survives and connects to the component containing the other lines.

For support 47 with at least one light line, the heavy-box check applies once all light lines lie in one component. Otherwise, a minimum separator for a pair of light lines either lies entirely in the deletion set or has a first vertex absent from it. The checker partitions the cases by this first absence, repeats the constrained flow calculation and checks every completion. It finds 29,038 cuts in 4,158 orbits. Direct relay covers solve 4,050 of these orbits for targets in the largest component. In 107 more, a relay block inside an outside component gives a weighted bound on the excess it can retain. The last orbit has two occupied rows, each with a perfect matching and a two-edge exit from every occupied vertex. The outside has 33 pebbles on 16 sites if the large component has no pair. Some matched edge then holds at least five pebbles, enough to collect four at one endpoint and enter the large component. Lean checks the local move as `edge_collects_four`.

The heavy-box check at support 47 uses 69,802 candidate components, 90,028 relay closures, and 872,461 exact outside profiles. The checks together cover the largest component at every support-47 cut. For cuts separating light lines, all 4,286 detached-target cases are also resolved. The native relay test handles 4,030, and the first stock-forest test handles another 138. The bounded-profile fallbacks resolve the remaining 118 cases after 3,655,927 exact profile checks.

For detached components at support 47, add the balanced-cut strips to the heavy-box catalogue. At boundaries 13–16 the global check resolves 9,929 component orbits. The native test discharges 1,404,146 cut completions and the reserve test handles the remaining 48. At boundaries 11–12 the global check resolves another 175 component orbits, with 18,661,387 native completions and 555 reserve checks. At boundaries nine and ten it resolves 40 orbits, with 229,540,931 native completions and 3,357 reserve checks. The reserve inequalities suffice in each range without pebble-profile enumeration.

The component templates resolve all 19 remaining component orbits with boundaries seven and eight at support 47. The check visits 6,443,518 cut completions. After direct relays, it handles 30,274 witnesses with a native reserve bound and 146 with the Python stock checks. Nine of those witnesses require exact replay, totaling 201 profiles.

The lower-boundary templates at support 47 also close every detached target with boundary five or six. The only remaining targets at this support are isolated vertices in the three degree-four root orbits \((1,1)\), \((1,2)\), and \((2,2)\).

For the target \((1,3)\), the candidate census adds the light-line exceptions and the balanced-cut strips to the heavy-box list. A detached component in a balanced cut lies in the union of the two rows indexed by the small factor lobe, or in the transposed union. At most four lines in the other direction are disconnected, so it has at most eight vertices. Enumerating connected subsets of the two strips covers this remaining shape family. At \((1,3)\) the exact checks resolve all 6,776 detached-component orbits at boundary eleven or greater. The reserve-aware templates resolve the nine orbits with boundary eight through ten. The isolated target check handles 925 templates, 1,933,216 cut witnesses, and 879 exact profiles. With the certified largest-component and separated-light-line cases, this completes support 47 at \((1,3)\) and its transpose.

For support 46, keep the target when counting seventeen holes. When no line is light, every row and column has two holes except for one row and one column with three. Use zero-based factor coordinates and put \(T=\{2,3,4,5,6,7\}\). Every surviving coordinate in \(T\) of a two-hole line belongs to that line's principal component. Let \(R\) and \(S\) be the indices in \(T\) of the two-hole rows and columns. Each has at least five elements. Any two rows indexed by \(R\) share a surviving column in \(S\), since at most four columns are excluded by their holes. Each column in \(S\) has a surviving row in \(R\). Consequently their principal components form one component \(W\).

Each of the rows in \(R\) contributes at least five vertices to \(W\), except when its two holes lie in columns 2 and 6. At most two rows can have that exception because at least one of these two columns has exactly two holes. This gives \(|W|\ge28\) when \(|R|=6\) and \(|W|\ge23\) when \(|R|=5\). In the latter case the triple row has its index in \(T\) and has a surviving cell in one of the at least five columns in \(S\). That cell lies in the principal component of its column and adds one vertex outside \(R\). Thus \(|W|\ge24\), which makes it the unique largest component among the 47 remaining vertices.

Outside \(W\), a cell in \(T\times T\) can occur only at the intersection of the triple row and triple column. In an ordinary column indexed by \(T\), a surviving detached vertex in row 0 requires a hole in row 6, and one in row 1 requires a hole in row 2. The two rows providing these holes have at most five holes in total. Transposing gives the same bound on the corresponding vertical sites. These restrictions and the line quotas confine the detached components to 34 masks in 12 symmetry orbits. Lean verifies the factor reachability, sizes, and necessary holes, along with the common surviving column argument. The integer checker handles the largest-component targets using relay covers for 24 region orbits and 41 closures. It also checks 71,231,565 cut witnesses for the 12 detached component orbits. This covers every target for the support-46 cuts with no light line.

With eighteen or nineteen holes and no light line, the SAT formula selects a two-hole row with index in \(T\) and puts its principal component in a closed set. Closure along surviving edges forces every vertex reachable from that component into the set. The formula also bounds the set by half of the surviving sites. Lean's LRAT checker accepted proofs that the formula is unsatisfiable in both cases, using 76,494 and 126,918 proof steps. Transposition applies the same bound to columns. Thus all the principal components of ordinary high-coordinate rows and columns lie in the unique largest component. Any detached high-coordinate cell then lies at an intersection of exceptional lines. The arm bounds use the quotas of rows 2 and 6 and of columns 2 and 6 as before.

The exact largest-component checks at eighteen and nineteen holes use 126 and 323 candidate component masks. There are 163 and 706 quota-compatible relay closures. The remaining 195 and 30,680 cut completions go to the exact escape bound, with 72 explicit stock profiles at nineteen holes. These cases cover the largest-component targets at supports 45 and 44 when every line has at least two holes.

The detached-target check at eighteen holes covers all 39 component orbits. It verifies 1,917,761,890 admissible cut witnesses with the relay criterion. Together with the largest-component check, this resolves support 45 for every target when every line has at least two holes.

When seventeen deletions separate light lines, the integral flow census gives 704,160 cuts in 56,546 orbits. Direct relay covers certify 54,282 largest-component cases. The other 2,264 use stock bounds for relay blocks and matching edges in the fringe. Suppose an occupied edge has a near endpoint with a two-edge route into the largest component. If that endpoint has stock \(p\) and the other has \(q\), then \(p+\lfloor q/2\rfloor\ge4\) gives a legal escape. In an unsolved placement its excess is therefore at most four, as checked by `adjacent_stock_one_exit`. When both endpoints have two-edge routes, the bound is two.

If the light lines share a component, every detached component lies in the heavy-line box. At seventeen deletions the integer census gives 86,458 component masks. Every union of detached sites has at most 23 vertices, so the component containing the light lines is the unique largest. After the relay covers and individual distance bounds, 73,147 cut witnesses remain. An exact profile replay resolves the first 35,500. Edge matching resolves 37,640 of the rest and relay blocks resolve seven. Together with the no-light and separated-light cases, this covers every largest-component target at support 46.

Lean proves the first-entry criterion in `solves_iff_first_entry`. If the largest component contains the empty target and a singleton at every other site, every solution has a first move into that component. Its preceding moves depend only on outside stock. Conversely, that first entry supplies a pebble that can follow an occupied path to the target. These two implications justify reducing such a stock profile to delivery at any vertex of the component.

The production replay for connected light lines covers 34,590 region orbits and 300,640 relay closures. The matching and relay-block bounds resolve all 73,147 cuts that reach those checks. For separated light lines, the detached-target check also passed. It uses 54,098 native routes and 4,736 reserve-aware stock checks, with 10,003,851 exact outside profiles.

The detached-component census for support 46 with connected light lines covers every component boundary of size at least nine. Boundary sizes fourteen through seventeen have 11,805 component orbits and 2,648,255 native cut witnesses. At sizes twelve and thirteen, the 443 component orbits use 38,136,500 native witnesses and 1,953 further stock checks. Sizes ten and eleven use 421,943,164 native witnesses and 24,978 further stock checks across 80 component orbits. At size nine, the 12 component orbits use 902,193,777 native witnesses and 23,976 further stock checks. Exactly one stock check uses a profile replay, and its 144 profiles all reach the target.

The accelerated reserve replay clears the final twelve component orbits at boundaries seven and eight across 28,803,030 candidate cut completions. It uses a shallow reserve bound for 133,893 witnesses and exact Python stock checks for 4,083. The 293 witnesses that require stock enumeration use 6,070 profiles. The detached census also clears the seven orbits at boundary six and the singleton \((1,4)\) at boundary five.

At support 46, the fixed cut `0x8080800085df44c` and singleton target \((2,4)\) have a separate exact certificate. The SAT formula fixes all occupied sites and only uses rooted symmetries that preserve that support. Lean accepts 816,672 proof steps over 1,037,385 input clauses. `python -m fixed_cut_cnf 11 0x8080800085df44c cut.cnf` regenerates the input at SHA-256 `65BC6BE7ACBF0322D59E1AF2A9A9B60DE70FFD97879A2205B4A975E778D1BAAE`.

The low-boundary component catalogue reduces support 46 to isolated targets in four root orbits. At \((2,4)\), Lean checks the largest-pile interval 12–19 in 1,251,250 LRAT steps over 1,499,721 clauses. The CNF and LRAT hashes are `870094509FAD771FD3C052BBF2838DDB7EE72185B97CCD264318E53BED3B4080` and `16023234DD1E4C6167D9801BC4C18A9F078041DE102F57E7B876356DADD244C2`. The resumed component census clears the entire singleton component `0x800` at \((2,4)\) with 78,557,948 candidate cuts and 303,906 stock profiles. The remaining support-46 and support-47 cases are isolated targets in the orbits of \((1,1),(1,2),(2,2)\).

## Configurations of small support on the original square

Every 64-pebble placement with **five through eight occupied sites** reaches every target. Fix a root \(r\) of eccentricity \(D\). On a shortest path \(P\) ending at \(r\), a source \(v\) with \(c\) pebbles can spend its own stock to deliver \(\lfloor c/2^{d(v,z)}\rfloor\) pebbles at one chosen \(z\in P\). Its largest weight contribution is

$$
g_P(v,c)=\max_{z\in P}2^{D-d(r,z)}\left\lfloor c/2^{d(v,z)}\right\rfloor.
$$

If the total is at least \(2^D\), sweep the path toward the root. The Lean proof `path_transfers_solve` combines the independent source stocks and certifies the sweep. Therefore an unsolved placement has sum at most \(2^D-1\) on each path. The exact Python search sums these inequalities across all shortest paths from farthest vertices, and computes the minimum remaining price for each mass and support by dynamic programming. At each vertex it also enforces the necessary bounds from a lexicographically maximal representative under the root stabilizer. Both reductions preserve every possible unsolved orbit.

The exhaustive search covers 21 root orbits. Assignments that survive the path tests can often be solved by pooling along a two-edge relay. After reserving the odd pebble at each common neighbor of source and destination, the donor buys one packet for two pebbles through each such relay. Each further packet costs four pebbles. Lean proves this move rule as `relay_discount_packets`. The rule covers 28 complete assignments at support five and 1,828 at support six.

For the unresolved assignments the demand search starts with one pebble at the target and works backward. A vertex with a deficit buys the missing packets from neighbors one step farther from the root. The generated sequence is replayed in decreasing distance with integer stock checks. The support-six search also uses 31 explicit move plans from a separate planner, stored as replayable certificates. Lean verifies each of the 31 move plans on `originalLemkeSquare` without using native evaluation. The full gate cross-checks the Lean and Python edge lists for the original factor.

The average inequality also certifies 131 root-orbit and support-size combinations by itself. It gives all placements up through support 21 at the root with zero-based coordinates \((6,6)\). For support sizes five through seven it settles 18 of the 21 root orbits in each size.

The cumulative gate checked 19 Lean modules and 61 named results in 258.20 seconds, with only the standard axioms. The kernel independently replayed the 31 concrete support-six certificates.

At support seven, fix the stock \(p\) of a farthest vertex \(a\) when \(d(a,r)=6\). For a vertex \(v\) on a geodesic from \(a\) to \(r\), failure implies \(p+2^{d(a,v)}C(v)<64\). The search incorporates that upper bound and the largest remaining stock for each remaining support. For a complete placement it also pools direct packets at a common destination. After each independent donor has sent full packets, its residual stock can discount the cost of one more packet from the distinguished source along a geodesic through that donor. Every generated plan is replayed with integer moves. The search reuses a plan on any placement that dominates the requirements obtained by following the plan backward. Lean checks the intermediate discount and the backward requirements. The pure Python support-seven run covered all 21 root orbits in 246.16 seconds. [Uyar, large-stack pruning](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/search/stack.cpp)

The same checker covers support eight across all 21 root orbits. The full integer enumeration in Python took 1,963.44 seconds. A separately implemented integer enumerator reproduced the search counts and routed the remaining placements on the six orbits that need more than the average bound.

For supports nine through eleven the three roots of eccentricity six use a stronger bound. Fix a farthest vertex \(a\) with stock \(p\). At a meeting vertex \(m\) on a shortest \(a\)-to-root path, buy \(K=2^{d(m,r)}\) packets at apex cost \(Q=2^{d(a,m)}\) each. A donor \(v\) on a shortest \(a\)-to-\(m\) path can discount one of these packets by \(\min(Q,2^{d(a,v)}C(v))\). The packet purchases are independent because they use disjoint stocks. If the largest \(K\) discounts total at least \(64-p\), the placement is solvable. During enumeration, reserve one slot for the current vertex and combine it with the largest \(K-1\) discounts already assigned. This gives an upper bound on the current stock in any unsolved placement. Lean checks the pooled purchase and the deduction from the discount total in `pooled_discounted_packets` and `discounted_meeting_solves`.

The Python checker constructs the exact path costs and distances, runs the integer enumeration, and checks each remaining placement. For supports nine and eleven the three eccentricity-six searches had no remaining placement. For support ten there was one, at \((2,2)\). Its move plan reached the root in the Python replay. The other 18 root orbits are checked with the original exact path search. An independent implementation reproduced the three eccentricity-six counts at each support. At support eleven the checks visited 6,062,875,753 nodes at \((2,2)\), 1,329,355,710 at \((2,5)\), and 24,339,331 at \((5,5)\). The replay across all 21 root orbits took 3,317 seconds.

Exact support-12 checks cover all 21 root orbits. Two of the eccentricity-six roots required 7,415,375,447 visited nodes at \((2,5)\) and 130,177,910 at \((5,5)\), with no placement surviving the bounds at either root. At \((2,2)\), the search also caps each later pile using all paths on which it can pool with an already assigned pile. If two sources alone meet the path threshold, every extension containing those two stocks is solvable. The integer search verifies all farthest-pile stocks from zero through 53. The final range, stocks 27–29, visited 7,532,428,012 nodes and resolved all 198 placements submitted to the exact move fallback. At support 13 the eighteen roots of smaller eccentricity and \((5,5)\) have exact coverage. The latter check visited 371,264,082 nodes.

The independent repository replay for antipodal stocks 27–32 at support 12 also passed. It visited 15,583,693,466 search states and resolved the 240 placements sent to its fallback. The verified result is in the shared cache.

At support 13 and \((2,2)\), one fallback placement has 47 pebbles at the antipode. A 21-batch geodesic route solves it, and Lean replays that route as `support13_antipodal_route`. A second checker purchases single-pebble offers from the large pile and joins pairs of offers along decreasing-distance edges. Auxiliary pebbles are assigned to distinct offers and each source purchase spends a separate part of the large pile. Lean checks the two-offer combination as `combine_priced_offers`. Each successful Python search expands its chosen offer into integer moves. [Uyar, priced-tree search](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/search/stack.cpp#L180-L213)

A route with backward stock requirement \(D\) can also be reused when some required pebbles are missing. Reserve \(D(a)\) at a source \(a\), then buy each deficit \((D(v)-C(v))_+\) at price \(2^{d(a,v)}\) per pebble for \(v\ne a\). A single budget for the reserve and all purchases suffices because the purchases can use disjoint parts of the source pile, even if their delivery walks overlap. Lean checks `purchase_configuration` and `paid_plan_solves`. The Boolean budget encoding agrees with 968 direct integer tests at \((2,2)\) and \((2,5)\). Exact replays validate 854 legal purchase-and-route sequences, including 333 where the original route's stock requirement is initially unmet.

The exact support-13 scans at \((2,2)\) cover antipodal stocks 0–20 and 40–52. The ranges 0–10, 11–20 and 40–47 visit 2,522,038,570, 52,490,910,132 and 4,599,141,734 states respectively. The checker resolves all 5 and 19,246 placements sent to the fallbacks, and the middle scan needs none. The support-13 scan at \((2,5)\) also passed for all antipodal stocks in 21,542,621,852 states. At support 13 the remaining placements are at \((2,2)\) with antipodal stocks 21–39.

The scans at \((2,2)\) also clear antipodal stocks 21–25, 26–32 and 34–39 in 94,074,901,111, 165,990,857,734 and 85,469,982,465 visited states, respectively. The three runs resolve all 10,518, 41,866 and 6,235 placements submitted to the exact fallbacks. The final run at antipodal stock 33 visits 13,064,935,280 states and resolves all 12,964 placements sent to the exact fallback. The integer searches therefore cover support 13 at all 21 root orbits.

At support 14, the accelerated integer search verifies every antipodal stock from zero through 51 at \((5,5)\), visiting 1,760,774,569 states without needing its exact move fallback. Lean checks the support-14 formula at \((2,7)\) in 1,550,031 LRAT steps over 1,360,754 clauses, which also covers \((7,2)\). Together with the earlier searches and rooted bounds, five target orbits remain at this support, represented by \((2,2),(2,4),(2,5),(3,5),(4,5)\). The integer search at \((2,2)\) clears antipodal stocks 45–51 in two ranges totaling 1,262,318,688 visited states and 426,710 fallback placements.

Lean also verifies support 14 at \((3,5)\) and its transpose in 1,163,949 LRAT steps over 947,023 clauses. The CNF and LRAT hashes are `CC5CEBEF474D4F995CEA11E7D59D53903C2BF3E4B2E44CC3C418E1C3B8481665` and `8E5220434344B652A3CF26BBFFD0614B87B7CC0285E189C3DC2D17EC2FF25520`. At \((2,4)\), Lean checks 2,197,603 LRAT steps over 1,365,133 clauses. The remaining three target orbits at this support are \((2,2),(2,5),(4,5)\).

At \((2,5)\), the exact integer scan completes antipodal stocks 18–51, visiting 68,106,443,678 states with 72 exact fallback placements. The sole antipode is \((5,2)\). At smaller antipodal stocks, other sites at distance five can hold 18–31 pebbles, so an antipodal cap of 17 and a cap of 17 at every site specify different ranges. The cycle-retained search with all piles at most 17 yields a relaxation model. An 18-batch route solves that placement, and Lean replays it.

At \((4,5)\), Lean accepts the largest-pile interval 16–31 in 794,589 LRAT steps over 1,277,746 clauses. The hashes are `4EA20B45086901234F19412D9CCB258635ECCC1695E110587FE75201F7F9B427` for the CNF and `F42C8BE53400849BF5FAEE69C1B7CA8A291BF844BE0F4433CC79314FA66BF185` for the LRAT. Lean accepts the interval 4–15 in 1,282,200 steps over 1,245,415 clauses. The hashes are `45D95494AAEA6286CBC392B39D77CF06AD1438B208FA1AB88D91A0DF435D0664` and `D69EE43559B9F07382ADB82422EAF97AA78B8F3AFD587BF240EB641F98014730`. The largest pile is at least five by the pigeonhole principle and at most 31 in an unsolved placement by eccentricity five. Together these certificates settle support 14 at \((4,5)\) and its orbit. The only remaining support-14 targets up to symmetry are \((2,2)\) and \((2,5)\). Both certificates are stored under `.ci-results/pebbling/support14/`.

For two fixed auxiliary piles, price one delivery at every vertex using a common purchasing pile. Split the auxiliary budgets between the two children of a pebbling move and add their prices. Splits with two nonempty budgets depend only on smaller states. When one child uses the entire auxiliary budget, the other child costs the usual power of two for that vertex. These latter transitions form a shortest-path problem with nonnegative costs. Splitting the budgets makes the child deliveries independent, even when their walks overlap. Lean checks the combination in `combine_three_source_deliveries`. The price recurrence was compared with 18,432 exact integer factor checks.

When fixing a rooted tree, each vertex can combine the pairs sent from all of its child subtrees. The subtrees use disjoint initial stocks, and the vertex can keep its entire initial pile for the merge. The SAT exporter can encode this collection with `--route-trees`. It shares threshold formulas when different trees use the same incoming subtrees. Exact Python replays and SAT assumptions agree on 11,910 placements on small rooted trees. Lean checks the merge in `collect_from_disjoint_branches` and replays a nine-batch tree route at support 13 with 25 pebbles at the antipode in `support13_midpoint_tree_route`.

An acyclic move schedule can also send pairs along several outgoing edges. In topological order, each vertex adds its incoming shipments to its own pile, caps its early shipments at the recorded quantities and sends all remaining pairs along its final edge. Every shipment is monotone in the available stock. The SAT exporter accepts these schedules with `--route-programs`. It ruled out precisely the 6,236 placements where a schedule delivered a pebble in a 6,500-placement exact comparison. Each positive result was replayed as legal pebbling moves. Lean checks the local split in `split_capped_pairs` and the sum of shipments in `send_budgeted_pairs`.

Two disjoint occupied paths can send a pebble from each of two initial pairs to an empty neighbor of the target. The last edge then solves the placement. An occupied neighbor needs just one such path. Lean verifies the two deliveries in `two_paths_produce_pair`. By the vertex-disjoint path theorem, failure at an empty neighbor implies the existence of a separator of at most one occupied vertex between the pair sources and that neighbor. The `--pair-separators` encoding agrees with exact path enumeration on 6,144 placements, including 4,684 schedules replayed as legal moves.

At a meeting vertex, a donor supplies all its full packets and can discount one more using its unspent stock. The total saving from the best \(k\) packets is the sum over rebate levels of the smaller of \(k\) and the number of packets reaching that level. The exporter can impose the corresponding purchase constraints with `--purchase-source` and `--minimum-source-stock`. When the purchasing pile and root have the meeting on a shortest path, the full-price budget is the cost of sending a single pebble from the purchasing pile to the root. The level counter agrees with an independent sorted-rebate check on 1,500 placements. Lean checks the level sum and the truncation to the largest rebates in `sum_discounts_by_level` and `count_largest_discounts`.

## Removing a pair of factor layers

In zero-based factor coordinates, deleting the adjacent pair \(\{0,1\}\) leaves a spanning \(K_{3,3}\) on the parts \(\{2,4,6\}\) and \(\{3,5,7\}\). The two removed coordinates have retained neighbors 6 and 2, respectively. Each removed pile of size \(q\) can therefore send \(\lfloor q/2\rfloor\) pebbles into the retained product. Lean proves the mass identity and preservation of solvability for any choice of these gateways in `retained_through_mass` and `omitted_layer_cost_of_unsolved`.

The retained product \(L_0\square K_{3,3}\) has rooted pebbling number 48 when the first coordinate is one of the original one-based sites 1, 3, 4, 5 or 7. The first three certificates have respectively 385,033, 291,993 and 320,516 clauses and were accepted in 494,871, 234,447 and 279,169 LRAT steps. The certificates at sites 5 and 7 have 327,633 and 242,417 clauses and were accepted in 958,481 and 201,910 steps. The first-factor automorphism permuting sites 4, 6 and 8 and the transitivity of the second factor extend the result to 42 labeled targets in the retained product. For the corresponding targets in the full square, an unsolved placement has \(\sum_{v\text{ in the removed layers}}\lceil C(v)/2\rceil\geq17\). Otherwise at least 48 pebbles reach the retained product and solve it. Kenter, Skipper and Wilson established the related products with \(K_{4,4}\) and \(K_{6,6}\). [Kenter, Skipper and Wilson, Proposition 13](https://arxiv.org/pdf/1905.08683#page=23)

The same checks give \(\pi(K_{3,3}\square K_{3,3})=36\). A single root represents the whole product by transitivity. Lean accepts the 95,088-clause formula in 100,774 LRAT steps. If both coordinates of a full-square target are retained, one can remove layers along both axes. After the first removal, add each received pair shipment to the pile already at its destination before sending pairs along the other axis. Accumulating 36 pebbles by either order suffices.

Deleting one-based site 5 and one of sites 4, 6 and 8 from \(L_0\) leaves an induced theta graph \(T\) whose three paths have lengths two, two and three. At the square of an internal vertex on the long path, \(\pi(T\square T,r)\leq 38\). Reflection of the long path independently in each factor gives this upper bound when both coordinates are internal vertices on their long paths. The 165,270-clause formula produced by `python -m core_deletion_cnf 1 1 theta38.cnf --core theta --ranked-purchases --both-core --mass 38` has SHA-256 `05B9E32EF32870104398D42AD907F0F46065A58EC25099D33F907C90FE66CA79`. Lean checks the binary LRAT proof in 807,536 steps. The proof has SHA-256 `C7F3921DCC2010A54B5299C3596078D1BF9A21C790D2B7B4A9915BFF21EFBD51`.

For any of the three original target orbits \((1,1),(1,2),(2,2)\), there are nine choices of theta subproduct. In each omitted pair of layers, send pairs from site 5 to site 7 and from the omitted twin to site 3. Do this along one axis, then along the other. Either order must retain at most 37 pebbles in an unsolved placement, giving 18 constraints. Equivalently, the two ceiling costs add to at least 27. Lean verifies the general composition and cost calculation in `transpose_retained_unsolved` and `two_axis_omitted_cost_of_unsolved`. The `--theta-square-caps` option encodes the 18 conditions. Its SAT answers agreed with exact legal layer transfers on 408 placements over the three root orbits.

The theta square has rooted pebbling number 36 when one target coordinate is an internal vertex of the long path and the other is an internal vertex of a short path. Twenty move sequences and their acyclic programs suffice to refine the 36-pebble formula. Lean replays all twenty sequences and checks 1,126,378 LRAT steps over 178,438 clauses. The CNF hash is `EB74026CBFF24B2332F98F7818A833084A8B7F596D93D468E0DF5A32375CA9C4` and the binary LRAT hash is `A4278E788F03E27AC1E0D4D4AA78B05A05B9309D62FF4C2F54FA8F636F63849B`. At the original targets \((1,4)\) and \((2,4)\), and their images under graph automorphisms, six retained theta subproducts contain the target. The two transfer orders give twelve constraints with retained mass at most 35. The SAT comparison agreed with exact transfers on 544 placements, including 356 that violate these constraints.

The rooted value 36 also holds when the second coordinate is a branch endpoint of the theta graph. Lean checks 392,763 LRAT steps over 135,114 clauses. The CNF hash is `C39C01D031C0D8DDE6120B5AA2A17F4AA0261943F3A802358456F99246D556D3` and the binary LRAT hash is `2C51A88DFEA875DF9213CF6CCDBD05735908EEDD38D7A31C0CFE1D55D78C1911`. This gives eighteen layer-transfer constraints at original targets such as \((2,3)\) and \((2,7)\). Exact moves and SAT agreed on 544 further placements.

Deleting any of \(\{3,4\}\), \(\{4,5\}\), or \(\{4,7\}\) instead retains a six-vertex theta graph with paths of lengths two, two and three between its degree-three vertices. This makes a separate deletion bound possible for roots whose coordinates were removed in the bipartite reduction. The rooted number of the corresponding theta product is a separate finite premise.

When every omitted layer is adjacent to the target layer, a rooted two-pebbling condition gives a dichotomy. An omitted layer of cost above eight sends two pebbles to its copy of the first-coordinate target, and the final edge solves. Otherwise sending the omitted layers' pairs preserves at least eight pebbles per retained layer. Lean checks this reduction in `retained_rooted_sufficient`. The sum of the ceiling costs over all layers is at most half the sum of total pebbles and support size, as proved in `layer_ceiling_budget`. At \((5,7)\), one may omit three neighboring layers to retain a five-cycle. Lean verifies a rooted upper bound of 46 for that retained product in 2,035,328 LRAT steps over 370,476 clauses.

One can first gather all adjacent layers' pairs into a receiving layer and keep that layer's entire stock. The resulting target layer must have mass at most seven in an unsolved placement. Where the rooted donor condition holds, each adjacent receiving layer must still have ceiling cost at most eight. Lean checks both in `gathered_target_mass_of_unsolved` and `gathered_donor_cost_of_unsolved`.

At one-based site 2 of \(L_0\), the only placement of ceiling cost above eight that fails to deliver two pebbles is \((0,0,0,1,9,1,1,1)\). Exact Python checks all 11,440 minimal odd profiles of ceiling cost nine and all 19,448 of cost ten. It also checks the 32 placements that extend the exceptional odd profile while retaining cost nine. Lean accepts the two LRAT certificates for the minimal-profile classification in 3,000 and 3,795 steps.

The exceptional donor can be resolved by adding one pebble at any of its eight sites. Its four pairs at site 5 can also resolve an adjacent layer with at least seven singletons. Lean replays the sixteen minimal transfer cases in `original_exception_one_more` and `original_exception_to_singletons`. A pair of adjacent layers that both neighbor the target has combined ceiling cost at most sixteen in an unsolved placement. An expensive member of the pair must equal the exception. The other member can send it one pebble if it contains a pair. If it has only singletons, combined cost above sixteen guarantees enough singletons to receive the exceptional layer's four pairs.

At \((2,7)\), omit the layer at site 5 and any two of the three layers at sites 4, 6 and 8. The two outer omitted layers are each adjacent to site 5. If both outer layers had ceiling cost above eight, each would be the exceptional donor. They could send four pebbles each to the same site in the target layer, allowing eight pebbles to pay for the three-edge route to the target. At least one outer layer therefore costs at most eight. Its cost and the other adjacent pair's combined cost are at most 24. Sending all omitted pairs to the target layer leaves at least 40 pebbles in the product with a five-cycle. Lean proves the conditional reduction `original_root_2_7_of_retained_cycle`. Its premises are the expensive-donor classification and the rooted 40-pebble bound on that product.

Working with all three choices shows that a retained bound of 41 suffices unless all four candidate omitted layers cost exactly eight. The ceiling inequalities behind this reduction are checked in `original_root_2_7_of_cycle41`. Lean rules out that exceptional cost profile in an original support-15–45 placement in 397,686 LRAT steps over 1,683,394 clauses.

The more general transfer argument uses a retained bound of \(k\) to force all three omission costs above \(64-k\) in an unsolved original placement. Lean checks this in `original_root_2_7_cycle_omission_costs`. Its support-15–45 formula with all three costs at least 22 is unsatisfiable in 1,223,563 LRAT steps over 1,699,733 clauses. This reduces the remaining premise to a rooted 43-pebble bound on the retained five-cycle product. The support ranges outside 15–45 at \((2,7)\) have separate exact coverage.

The six-vertex theta graph satisfies odd two-pebbling at each root. The integer check covers 2,772 six-pebble placements and 4,752 minimal costly donor profiles across the six roots. Consequently the product of the theta graph and the five-cycle has pebbling number 30. Deleting two first-factor layers in any of the three ways that retain this theta graph therefore gives a mass bound of 29 on an unsolved retained five-cycle product. [Herscovici, Pebbling Cartesian products of \(C_5\)](https://www.sciencedirect.com/science/article/pii/S0012365X25005515)

Duplicate site 1 of \(L_0\), joining the new site 9 to sites 1, 2 and 7. The resulting graph \(L_0^+\) has pebbling number 9 and satisfies odd two-pebbling. The exact Python check covers 218,790 placements of size 9 and 393,822 minimal ceiling profiles of score 10, counted over the nine targets. For a specified positive ceiling score \(s\), the minimal representative is a pile of \(2s-1\), so each profile requires at most 19 pebbles. The odd-two condition gives ceiling score at least 10 and dominates one of these profiles. Lean accepts the 18 LRAT certificates, and `twin_enlargement_checks.py` reproduces the inputs byte for byte.

Collapsing site 9 onto site 1 maps every enlargement edge to an original edge or a vertex. A move along a collapsed edge can be replaced by retaining the two pebbles at its image, which dominates the single output pebble. Lean checks the generic retraction argument and its application to \(L_0^+\square H\). Herscovici's theorem gives \(\pi(L_0^+\square C_5)\le45\), hence \(\pi(L_0\square C_5)\le45\). The original square reduction then requires all three cycle omission costs to be at least 20 in any unsolved 64-pebble placement at \((2,7)\). [Herscovici, Pebbling Cartesian products of \(C_5\)](https://www.sciencedirect.com/science/article/pii/S0012365X25005515)

The threshold-20 formula for supports 15–45 is unsatisfiable. Lean accepts 1,772,692 LRAT steps over 1,699,967 clauses. The regenerated CNF matches SHA-256 `47C633F42312B42477B0F8E50B89BB63EE21050E261CF4C99BF333D7921BD934`, and the binary LRAT has SHA-256 `A5B98A6BF6463ABBDC8033E14F2E3CCB513912AE19EF59EEBECA048D6940E780`. The reproducible exporter and certificates are in `.ci-results/pebbling/root-2-7/`. The Lean theorem `original_root_2_7_sufficient_of_ranges` combines the cycle transfer with the exact support and pile ranges. With the previously checked exterior ranges and piles of at most three, every placement of 64 pebbles reaches \((2,7)\). A configuration of one pebble on each nontarget proves the lower bound of 64. Transposing the factors gives the same value at \((7,2)\). The combined exact coverage now comprises 10 of 21 root orbits and 33 of 64 labeled targets.

The cycle projection exporter also uses retained \(C_5\square C_5\), \(C_5\square\Theta\) and \(C_5\square K_{3,3}\) mass caps of 24, 29 and 29. A second-axis projection must form pairs after adding all first-axis arrivals. The SAT encoding and direct integer stock transfer agree on 720 sampled placements across four representative targets. [Herscovici and Higgins, The pebbling number of \(C_5\times C_5\)](https://www.sciencedirect.com/science/article/pii/S0012365X9700229X)

Wang's complete-multipartite product theorem applies to \(L_0^+\) and \(C_4=K_{2,2}\). The same retraction gives \(\pi(L_0\square C_4)\le36\). The exporter uses each four-cycle in the six-site bipartite core that contains the target layer. It also uses every retained edge containing the target layer, with the separately verified \(\pi(L_0\square K_2)=16\). Route the omitted layers in decreasing order of distance to the retained set, forming pairs after including earlier arrivals. The mass must stay at most 35 or 15, respectively, in an unsolved placement. Direct integer transfers agree with each SAT encoding on 720 sampled placements. Four additional satisfying edge-cap profiles also agree with direct transfers. At \((2,5)\), retained edge projections rule out all 29 early support-14 relaxation models from the five-cycle and four-cycle runs. [Wang, Theorem 1](https://www.sciencedirect.com/science/article/pii/S0012365X00001771) · [Gao and Yin](https://www.sciencedirect.com/science/article/pii/S0012365X16302916)

For each target coordinate, keep it and two of its neighbors. The two retained paths span a \(3\times3\) grid with the target at its center. Exact Python solves all 24,310 nine-pebble placements at that center, and Lean accepts the certificate in 3,388 LRAT steps over 7,869 clauses. The `--centered-grid-caps` option therefore requires the retained stock to be at most eight. It sends pairs inward along the first axis, then recomputes the pairs from the merged piles on the second axis. Both axis orders agree with exact stock transfers on 720 sampled profiles at four representative targets.

The same three-site path has a rooted product bound of 24 with \(L_0\) when the target is in its middle layer. If a leaf-layer ceiling cost is at most eight, send its pairs to the middle layer, leaving at least 16 pebbles on \(L_0\square K_2\). If both leaf costs exceed eight, each leaf either delivers two pebbles at its copy of the target or has at least four pairs by the exact original donor classification. In the latter case, sending both sets of pairs leaves at least eight pebbles in the middle layer. The order gives the matching lower bound. Lean checks the conditional argument in `.ci-results/pebbling/centered-grid/CenteredStar.lean`. The 24-pebble projections did not remove any of 31 sampled relaxation models at \((2,5)\); the ranked packet purchases cover all 31.

In the retained 40-vertex product at \((2,7)\), the direct distance bound handles piles of at least 32. For antipodal stocks 31 and 30, the pair-transfer caps leave 11,440 and 20,878 placements, respectively, after reflecting the five-cycle about the root. Exact integer checks resolve them all. Simple routes with at most eight edges handle all but 5,005 and 6,948 cases, respectively. Every remaining case has an explicit route checked by the integer replay.

## Exact factor delivery for row and column transfers

The original factor can deliver \(t\) pebbles to a target of eccentricity two from any \(4t+4\) pebbles, and to a target of eccentricity three from any \(8t\) pebbles. The integer check covers 4,258,546 bounded placements across six factor-root orbits. It checks exactly the threshold sizes with every pile below four or eight, respectively. When a larger pile exists, reserve four or eight pebbles there to buy one delivery along a shortest path. Induct on the remaining demand. Lean proves this extension as `linear_demands_from_bounded`. These upper thresholds agree with Uyar's exact factor theorem. [Uyar, FactorSharp.lean](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/lean/GrahamPebbling/FactorSharp.lean)

For a row of mass \(m\) with \(p\) pebbles already at its target, this certifies delivery of \(t\) whenever \(m+(c-1)p\ge ct+b\), with \((c,b)=(4,4)\) or \((8,0)\). Reserve the target pile and apply the demand bound to the rest. Working on all rows independently gives a configuration in the selected column. Lean checks both the credit inequality and the product transfer.

The subsequent cumulative gate checked 21 Lean modules and 66 named results with only the standard axioms. It replayed the retained concrete move certificates and checked the 52-site cut census, the bounded factor placements, and the support-seven search in 964.08 seconds.

## Weighted packet covers at middle support sizes

At the root \((1,3)\) in the published one-based labeling, every 64-pebble placement with **support from 8 through 36** is solvable. At \((5,7)\) the same method establishes **supports 8 through 30**. In both cases the result also holds at the transposed root by graph isomorphism. The certificates combine integer necessary inequalities for unsolved placements and check their simultaneous effect at each fixed support by dynamic programming.

If a rooted subgraph \(K\) can solve every placement of \(|K|\) pebbles, each site can independently send full packets to its nearest site of \(K\). Therefore an unsolved placement satisfies \(\sum_v\lfloor C(v)/2^{d(v,K)}\rfloor\leq |K|-1\). For a weight row with constant peak on the nonroot sites of a sufficient core, weight zero at the root, and a neighbor of at least twice the weight at each positive fringe site, unsolvability implies \(\sum_v w(v)C(v)\leq\sum_v w(v)\). Move pairs off the positive fringe toward larger weights until it holds at most one pebble per site. The total weight never decreases, and the core stock has size at most \(|K|-1\).

First shipping each pile independently to the destination that contributes the most weight strengthens that last inequality to

$$
\sum_v \max_u w(u)\left\lfloor C(v)/2^{d(v,u)}\right\rfloor \leq \sum_v w(v).
$$

Lean verifies the core transfer, the fringe weight bound, and the lifting of any necessary weight inequality through independent packet transfers. The verifier checks every retained weight row and its core geometry. It checks the small cycles, prisms, five-vertex nonrectangular cores, and rooted donor factors by exact enumeration. The centered-layer reduction uses the existing deletion bound to lift a rooted donor condition to a star product. The cycle product cores use the published product inequality for cycles. [Herscovici](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.10080) · [Uyar, weight rows for root 2](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/search/certificates/fiber2.json) · [Weight rows for root 38](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/search/certificates/fiber38.json)

The cumulative gate for support eight and the weighted packet covers checked 23 Lean modules, 71 named results, and the 31 retained move plans in 581.81 seconds. All audited results used only the standard axioms.

The cumulative gate for supports nine and ten and the root \((5,7)\) cover checked 24 Lean modules, 73 named results, and the same 31 retained move plans in 538.81 seconds. It checked the source fingerprints before and after the run and found only the standard axioms in the audited results.

Independent moves within a partition strengthen the weighted covers. For each local assignment and each necessary inequality, the checker maximizes its score across the integer configurations reachable by moves confined to that group. Groups use disjoint stocks, so the maximizing moves for a fixed inequality can run together. The resulting necessary inequalities may be combined with nonnegative integer coefficients, even when different rows select different moves. The exact mass-and-support program combines these scores from single-edge groups or four-vertex Cartesian squares. This covers supports 37–43 at \((1,3)\) and support 31 at \((5,7)\), as well as both transposed roots. The support-42 certificate splits on whether \((1,4)\) is empty or holds one pebble. A pair there would already reach \((1,3)\). Lean checks the general score combination in `partition_score_necessary` and `combine_partition_scores`.

At \((1,4)\), ten weighted integer covers finish supports 15–24 and extend to the other five targets in its orbit. These covers use rooted Class 0 rectangles, with the retained theta square among the terms at support 24. They sum the scores over the root stabilizer and minimize at exact mass 64, fixed support and largest pile from four through fifteen. The integer lower bound exceeds the weighted budget in every case. Two implementations agree on all ten minima, with a gap of 3,967,748 in certificate units at support 24.

Independent moves within a partition into 32 edges extend this result to supports 25–30. For each term and each pair, maximize the score over all locally reachable stocks. For every local mass, support and largest-pile flag, minimize the resulting combined fee. The exact integer program combines the 32 tables. Two implementations agree on all six minima. The gaps in certificate units, in support order, are 194,044,290, 16,739,132, 22,897,330, 18,254,256, 9,353,040 and 3,250,812.

Partitioning both axes by their matching yields sixteen four-cycles. For each local stock, allow every sequence of moves within its four-cycle. A sequence producing a pile at the shortest-walk price solves the original placement and removes that local stock from the minimization. The retained five-cycle by theta product supplies an additional 29-pebble cap. Exact integer checking covers supports 31–33 at \((1,4)\) and its orbit, with gaps 17,290,432, 5,414,388 and 14,769,034. The remaining support range there is 34–45.

The gate for support 51 and the partition covers checked 26 Lean modules, 77 named results, and the 31 retained move plans in 495.78 seconds. It found only the standard axioms in the audited results.

The gate for the support-42 split and the fourteen- and fifteen-deletion checks audited 27 Lean modules and 80 named results. It replayed the 31 retained moves without warnings and checked source integrity in 520.33 seconds. The audited results used only the standard axioms.

The next gate included the exact support-eleven search and the support-47 largest-component checks. It checked 29 Lean modules, 88 named results, and the 31 retained move plans in 745.08 seconds. The wider detached-target checker separately reproduced the support-49 census at \((1,3)\) and the thirteen-cut census at all 554 component orbits with boundary at least seven.

In the support-44 search at \((1,3)\), one placement resisted the initial path rules and the time-limited move solver. Its occupied sites form one 44-vertex component. The stock-forest bound resolves all placements with those occupied sites. It gives a nine-batch move plan for the recorded placement. Lean replays that placement as `support44_forest_route`.

The same search now uses exact factor delivery up to four pebbles. Start with the desired final pile in the factor, work backwards through a move, and keep only componentwise minimal requirements. The predecessor operation is monotone, so dropping a requirement that dominates another also drops only redundant predecessors. The verified factor demand bounds give a finite mass limit on the minimal requirements. In the product, each factor fiber can independently provide its attainable credit to a chosen receiving line. An exact factor requirement on those credits reaches the receiving line's target. A final walk in the other factor can take the result to the original target. Lean verifies the combination in `fiber_projection_walk_solves`.

The SAT check at support 44 and \((1,3)\) covers every placement with piles at most three. Its formula describes an unsolved placement with the exact mass, support, and stack cap. It excludes placements that can deliver by exact factor projections. For each empty relay it also requires a cut of at most one occupied vertex between the relay and every donor. If the relay holds a singleton, none of the donors can reach it through occupied vertices. The two-path flow argument proves the empty-relay condition. Lean checks the legal moves in `shared_stock_paths_cross_hole`, including paths that share a pile holding four pebbles. The Python exporter uses sequential cardinality counters and the original factor requirements without sampled move certificates. The exported formula had 27,396 variables and 161,851 clauses. Lean's LRAT checker accepted the solver proof in 245,152 steps. Replacing the support equality by the interval \(44\le |\operatorname{supp}(C)|\le46\) gives a second accepted certificate, with 161,917 clauses and 255,688 proof steps. Thus all three remaining support sizes at this root are covered when the largest pile is at most three.

Adding shortest-path clauses extends the support-44 check to piles of at most five. For each path the verifier generates the stocks of minimum solvable weight. The positive weights are powers of two. If a placement had weight strictly larger than the threshold, removing a pebble of the smallest positive weight would preserve solvability, since that weight divides the threshold and every other positive contribution. Thus the minimal stocks can be enumerated at equality. The cap-four formula has 347,606 clauses and its proof has 419,712 steps. The cap-five formula has 407,934 clauses and its proof has 894,677 steps. Lean's LRAT checker accepted both.

The exact largest-pile-six case at support 44 has an accepted certificate with 587,915 clauses and 1,560,161 proof steps. The largest-pile-seven and largest-pile-eight cases have accepted certificates with 643,559 and 642,580 clauses, respectively, and 2,596,313 and 955,317 proof steps. The combined support-45 and support-46 check for all piles at most five also passed, with 407,914 clauses and 1,019,671 proof steps.

The compact geodesic formula records maximum arrivals on paths whose distances to the root decrease at each step. It shares the arrival thresholds of common path prefixes. Lean's LRAT checker accepted a certificate for supports 44–46 at \((1,3)\) when the largest pile is at least nine, with 853,913 clauses and 1,376,579 proof steps. Independently, the fiber, relay, and shortest-path formula with piles at most three at \((2,2)\) covers supports 22–48, using 176,291 clauses and 4,300,627 proof steps. The current exporter reproduces that formula byte for byte. With 64 pebbles a cap of three requires support at least 22.

Lean's LRAT checker accepts cap-three formulas at nineteen other root orbits, including the seven also covered by Uyar's pinned results. Together with the exact results for \((1,3)\) and the accepted cap-three certificate at \((2,2)\), this independently excludes a largest pile of at most three at every root. [Uyar, root coverage](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/RESULTS.md#root-coverage)

An unsolved placement at \((2,2)\) on supports 16–27 must have a largest pile of at least five. Lean accepted the capped formulas for supports 16–20 and 21–27 in 531,347 and 1,035,826 LRAT steps. The two formulas have 425,413 and 433,461 clauses respectively.

At \((2,2)\), piles capped at four are also covered on supports 16–20. At most three pebbles per occupied site accounts for at most 60 pebbles, so at least four sites must hold four. Adding this consequence of the mass and support constraints gives a formula with 425,413 clauses. The streaming Lean checker accepts the certificate in 531,347 steps.

A stronger arrival can extend one delivery from a higher layer and add direct packets from other neighbors in that layer. The primary delivery uses no other stock from its own layer. Lean checks the disjoint-stock combination in `layered_arrival_step`. The same reserve allows an additional final contribution from neighbors in a lower or the same layer. For dense placements the cardinality counters can also use the equality between the number of holes and the excess above one pebble per occupied site. The accepted certificates now cover every support-44 placement at \((1,3)\) and its transpose.

For a two-step relay, the verifier can require an integer vertex-capacity cut that blocks the four pebbles needed there. Route capacities reserve one pebble for a unique passing route at a singly occupied site, and two for each route at a shared site. Source arcs separately cap the number starting at each pile by its number of pairs. Lean checks the stock inequality in `capacity_pays_for_occupied_routes` and checks the replay of the four deliveries and final moves. The Python SAT encoding agreed with 1,386 independent integer flow checks.

The layered-arrival and excess-counter certificate covers largest piles from six through eight at all three support sizes 44–46 at \((1,3)\). Lean accepted its 576,259-clause formula in 2,961,140 proof steps. Together with the smaller- and larger-pile certificates, it closes supports 44, 45, and 46. Combining those sizes with the other exact support checks yields

$$
\pi(L_0\square L_0,(1,3))=\pi(L_0\square L_0,(3,1))=64.
$$

The lower bound is the 63-pebble singleton placement on the nontarget sites. These two targets lie outside the 27 labeled targets certified at 64 in Uyar's pinned results. [Uyar, root coverage](https://github.com/aliuyar1234/verified-combinatorics/blob/119cd44bb8ee8a8909150754136c0ff10288afb2/34-graham-pebbling/RESULTS.md#root-coverage)

The final formula reproduces byte for byte with `fiber_projection_cnf.py 2 44 8 output.cnf --support-upper 46 --minimum-largest-pile 6 --layered-paths --count-excess`. The input uses zero-based site 2 for the published target \((1,3)\). Run CaDiCaL with `--lrat=true`, then run `CheckPebblingLRAT.lean` with the DIMACS file and proof.

The checker also supports `--stream-binary` for large certificates. It uses the standard Lean parser on each complete block of LRAT actions and carries the verified clause state across blocks. Lean proves that each step and each chunk preserves the unsatisfiability implication. On a 31,126,394-byte cap-three proof, the standard and streaming checks agree on 142,539 input clauses and 328,644 proof steps.

For \((5,7)\), Lean accepted two certificates for supports 32–48. The 282,772-clause formula covers piles of at most four in 1,730,980 proof steps. The 528,990-clause formula covers a largest pile from nine through 31 in 4,741,881 steps. This target has eccentricity five, so a pile of at least 32 reaches it along a single shortest path. At supports 46 and 47 no remaining detached-component orbit with boundary at most six contains this target or its transpose, as checked against the component catalogues. The larger boundaries and the largest-component checks finish both support sizes there.

Six integer weighted covers finish supports 32–37 at these roots. The verifier sums each selected floor inequality over the root stabilizer, then minimizes the positive weighted sum over exact mass 64 and the specified support with largest pile from five to eight. The minima exceed the corresponding weighted budgets by 150,846,360, 117,993,448, 33,500,800, 36,101,244, 17,015,976 and 9,316,784 in certificate units. An independent implementation reproduced every minimum.

Lean accepted a certificate for every remaining case at \((5,7)\), covering supports 32–45 and largest piles from five through eight. The formula uses the 48-pebble bounds on the two copies of \(L_0\square K_{3,3}\) and the 36-pebble bound on \(K_{3,3}\square K_{3,3}\) after successive layer transfers. It has 87,947 variables and 541,602 clauses. Lean's streaming LRAT checker accepted 6,477,537 proof steps. The CNF SHA-256 is `EF34A8633645630ECE0207B17C0C04A199DA903F3F9BA91772A3E183940FD853` and the binary LRAT SHA-256 is `00A4C79679D215C3DBFEF89EC6DCC33453E80E066F3D086FC6819E70B5E6B9D8`. The production exporter reproduces the certified CNF byte for byte.

```
python -m fiber_projection_cnf 38 32 8 root38.cnf --support-upper 45 --minimum-largest-pile 5 --count-excess --layered-paths --side-supply --relay-capacity --k33-retained-caps
```

The lower supports, higher supports and largest-pile cases together give rooted pebbling number 64 at \((5,7)\). The factor interchange automorphism gives the result at \((7,5)\). Lean verifies the walks of length at most five, the case split in `original_root_5_7_sufficient_of_ranges` and the rooted order lower bound from 63 singletons. The accepted CNFs, proof traces and checker logs for the retained cores and the three largest-pile cases are archived in the workspace under `.ci-results/pebbling/root-5-7/`.

The stock-forest gate checked 30 Lean modules, 91 named results, and the 31 retained move plans in 1,033.31 seconds. The detached support-49 checks and the full support-47 light-line checks also ran as separate exact verifications.

The reserve-routing gate included the final support-49 templates and the separated-light-line checks at support 47. It checked 30 Lean modules, 97 named results, and the 31 retained move plans in 1,473.06 seconds. The LRAT certificates were checked in separate runs of the standard Lean checker.

The next cumulative gate added the balanced support-46 census and six factor and connectivity lemmas. It checked 30 Lean modules, 103 named results, and the 31 retained move plans in 1,460.72 seconds.

The next gate also verified the largest-component cases with eighteen and nineteen holes and audited the new layered, capacity, and stock arguments. It checked 30 Lean modules, 110 named results, and the 31 retained plans in 2,055.83 seconds.

The first-entry gate checked 30 Lean modules, 115 named results, and the 31 retained plans in 1,435.47 seconds.

## A parity potential and an obstruction to reducing to Class 0

Assign each vertex \(v\) a pair coefficient \(2w_v\) and an odd-remainder coefficient \(o_v\), with \(0\le o_v\le w_v\). Define

$$
\Phi(C)=\sum_v \left(2w_v\lfloor C(v)/2\rfloor + o_v(C(v)\bmod 2)\right).
$$

Removing two pebbles at \(x\) costs \(2w_x\). Adding one at \(y\) gains either \(o_y\) or \(2w_y-o_y\), depending on the preceding parity. Thus \(\Phi\) is nonincreasing if each directed edge \(xy\) satisfies \(2w_y\le 2w_x+o_y\). A solvable placement has \(\Phi(C)\ge o_r\). This recovers the usual linear distance-weight condition when \(o_v=w_v\). It also allows odd remainders to be free at a local distance maximum. [Hurlbert, distance weights](https://glennhurlbert.github.io/Papers/WFLGPpub.pdf)

At a root of eccentricity \(d>0\), use \(w_v=2^{d-\operatorname{dist}(v,r)}\). Assign \(o_v=0\) at the set \(T\) of local distance maxima and \(o_v=w_v\) elsewhere. A local maximum has no neighbor farther from the root. Place \(2^d-1\) pebbles on a farthest vertex and one on each other member of \(T\). Its potential is \(2^d-2\), giving

$$
\pi(G,r)\ \ge\ 2^d+|T|-1.
$$

The same argument applies to nonnegative integer heights that change by at most one on an edge, with a root of height \(d\) and marked height peaks including a height-zero vertex. In a product, the sets of local distance maxima multiply under Cartesian product, so this lower bound by itself cannot contradict the product of the two corresponding rooted lower bounds.

A potential reduction of Graham's conjecture would give every graph \(G\) a Class 0 enlargement on \(\pi(G)\) vertices together with a retraction to \(G\). The graph map may send an edge to a single vertex or to an edge. For example, replacing vertices by cliques and each original edge by a complete bipartite graph between its two fibers gives such a map. The six-cycle obstructs this approach. For any newly added vertex \(x\), choose the base root opposite its image and compose the truncated distance height with the retraction. The new vertex and the original vertex it maps to have height zero, while the root has height three. The split of eight pebbles as seven and one on those two vertices has potential six, below the required eight. The same obstruction applies to every even cycle \(C_{2k}\) with \(k\ge3\), whose pebbling number is \(2^k\) and whose every vertex has eccentricity \(k\). The Lean theorems certify the coefficient criterion, the peak lower bound, the general retraction obstruction and its six-cycle specialization. Exact Python also verifies the six-cycle pebbling number at every root. [Hurlbert, cycle pebbling numbers](https://glennhurlbert.github.io/Papers/WFLGPpub.pdf#page=11)

The full gate audited 37 results across eight modules in 36.51 seconds without warnings or extra axioms. The finite check used all four source and destination parity combinations in 23,548 coefficient cases and checked all 7,722 eight-pebble six-cycle placements by root. Four cached aggregates saved an estimated 325.31 seconds, with no invalidations after adding the independent potential checker.

## Reducing factors with few missing edges

The column deletion argument also works in an induced product when each deleted column is adjacent to the target column. Fix \(r\) in the first factor and a sufficient rooted bound \(p\). Assume every column \(D\) with \(\sum_x\lceil D(x)/2\rceil>p\) that cannot deliver two pebbles at \(r\) has at least \(a\) disjoint pairs.

Suppose the second factor has at most \(d\) nonneighbors at each vertex, excluding the vertex itself. Choose a failed rooted product of smallest order \(n\ge m\) in this family, with at least \(np\) pebbles. If \(n>m\), each column adjacent to the target must cost more than \(p\) to remove. Otherwise, transfer its pairs to the target and delete the column. The induced graph preserves the missing-neighbor bound, and the new placement still has at least \((n-1)p\) pebbles. A solution there would lift to the original product. Each of the at least \(n-1-d\) adjacent columns must also fail to deliver two pebbles to its copy of \(r\). Compressing all their pairs into the target column gives \((n-1-d)a<p\). Hence \(p\le(m-d)a\) rules out \(n>m\).

For a clique with a matching deleted, take \(d=1\) and \(m=4\). Every four-vertex member has a spanning \(C_4\). Thus if \(3a\ge p\), the single product \(G\square C_4\) controls all matching-deleted clique factors of order at least four. The eight- and nine-vertex Lemke computations meet this donor condition with \(a=4\). The corresponding \(C_4\)-product upper bounds remain additional premises. The Python trial checked 44,616 neighborhood and induced-removal cases through order six, and checked the spanning cycle in all ten labelled four-vertex instances. The full gate certified the general reduction in 43.38 seconds, audited 41 results in nine modules, and compiled without warnings or axioms beyond the standard three. The existing finite certificates were reused.

## The attached research

The archive contains seven PDFs and six distinct papers. The two Pleanmani copies differ in the publisher cover and running text. Their mathematical text agrees. Here \(q\) counts occupied vertices and \(o\) counts odd piles. The two-pebbling property guarantees two pebbles at the root when \(|C|+q>2\pi(G)\). Its odd version assumes \(|C|+o>2\pi(G)\).

| Paper | What it proves and how |
|---|---|
| Herscovici, Hester and Hurlbert, *Generalizations of Graham’s Pebbling Conjecture* | Maximizing over individual targets gives equivalences for families of targets. Attaching a leaf and projecting its pebbles back at double value propagates a universally rooted product inequality through powers of two in either demand. The weighted-edge and target-selectable counterexamples concern modified games. Their implication from the rooted product statement to the ordinary product statement is one-way. [Paper](https://arxiv.org/abs/0905.3197) |
| Stephen S. Wang, *Pebbling and Graham’s Conjecture* | Theorem 1 covers a complete multipartite factor and an odd-two-pebbling partner. The proof separates neighbors and nonneighbors of the root, transfers pairs while preserving the necessary odd residues, and inducts on the nonneighbor fibers. Theorem 2 gives an infinite family failing even odd-two-pebbling. Its distance-weight argument confines a putative solution to moves toward the root. [Paper](https://doi.org/10.1016/S0012-365X(00)00177-1) |
| Z. Wang, Zou, Liu and Z. Wang, *Graham’s pebbling conjecture on product of thorn graphs of complete graphs* | For the stated family with \(p_i>1\) leaves at every clique vertex and \(n\geq2\), the number is \(2(n+1)+\sum_i p_i\). The graph has the two-pebbling property and satisfies the product bound with a two-pebbling partner. The proof uses extremal leaf piles, transmitting paths, and rooted spanning trees with exactly calculated path partitions. [Paper](https://doi.org/10.1016/j.disc.2008.09.045) |
| Xia, Pan, Xu and Cheng, *Graham’s pebbling conjecture on Cartesian product of the middle graphs of even cycles* | Corollary 2.7 bounds the \(t\)-pebbling number of \(M(C_{2n})\) by \(t2^{n+1}+2n-2\). Theorem 2.8 covers both half-lengths at least five and differing by at least two. Theorem 3.2 covers targets with at least one inserted coordinate. The proofs use binary path weights and the guaranteed yield from each fiber. [Preprint](https://arxiv.org/abs/1705.00191) |
| Pleanmani, *Graham’s Pebbling Conjecture Holds for the Product of a Graph and a Sufficiently Large Complete Graph* | Counts floor-pairs per pile, projects them into the target column and uses transmitting paths in occupied fibers. Proposition 2.1 gives \(ng+2p-2\). For \(p>g\), Theorem 2.4 proves Graham’s bound when \(n\geq 2(p-1)/(p-g)\). [Paper](https://digitalcommons.georgiasouthern.edu/tag/vol7/iss1/1/) |
| Chen, Yin and Gao, *The Graham’s pebbling conjecture for products of matching-deleted complete bipartite graphs* | For \(s\geq r\geq4\) and a deleted matching of size \(k\leq r\), the factor has pebbling number \(r+s\) and the two-pebbling property. The product bound holds with any two-pebbling partner, including two such factors. They first delete a maximum matching, use transmitting paths, then split the product into smaller bipartite, star or edge pieces and induct on \(r\). Restoring edges transfers the bound. [Paper](https://combinatorialpress.com/article/ars/Volume%20107/volume-107-paper-7.pdf) |

The 2017 preprint’s Problem 3.3 asks about equal and consecutive half-lengths. Xia, Pan and Xu’s **2016** journal paper already proves that every even-cycle middle graph has the two-pebbling property (Proposition 3.4) and satisfies the product inequality with every odd-two-pebbling partner (Theorem 3.8). Since \(o\leq q\), these results imply the product inequality for all pairs of those middle graphs. This is a consequence of the literature. [2016 paper, pp. 131 and 133](https://ajc.maths.uq.edu.au/pdf/65/ajc_v65_p124.pdf)

## Verification and remaining problem

Run `python .build/projects/GrahamsPebblingConjecture/verify_python.py` for exact finite coverage, or `python .build/projects/GrahamsPebblingConjecture/verify_build.py` from the repository for the full gate. The latter checks pinned dependencies, source integrity, Lean warnings and the named theorems’ axiom closures. It uses the repository’s shared verification cache. The first finite run validated 24 root certificates and one aggregate checker in 8.45 seconds. The subsequent full gate reused the aggregate check, completed in 31.61 seconds and reported only `propext`, `Classical.choice` and `Quot.sound` for the 12 audited theorems.

The dense-factor cycle checked 26,705 relay-incidence identities on all labeled graphs through order five. The full Lean gate then certified the dense criterion, the bounded-complement theorem and the matching-deleted clique corollary. It audited 20 results across five modules in 32.83 seconds without warnings, using only the three standard axioms above. There was one aggregate Python cache hit, zero invalidations, and 8.17 seconds of estimated finite verification time saved.

The clique reduction uses a direct edge from each discarded column to the target column. The dense-factor criterion supplies an alternative when enough common neighbors are available. The conjectured value \(\pi(L_0\square L_0)=64\) remains open. Pulaj, Wood and Yerger's bilevel computation on products of eight-vertex Lemke graphs covers initial support of size at most four. In a preprint revised December 2026, Ali Uyar reports a Lean-checked upper bound of 78 on the original Lemke square (his \(L_1\) is our \(L_0\)). The proof combines rooted weight functions with nonlinear fiber-transfer inequalities, and the exact checks accompanying the paper obtain 64 at 27 of its 64 roots. We use the preprint as a benchmark. [Pulaj, Wood and Yerger](https://arxiv.org/abs/2411.19314) · [Uyar, Theorem 1.1 and §2](https://aliuyar.dev/papers/math/graham-pebbling-lemke.pdf?v=8ed26c31)

Any 64-pebble counterexample for the original square must therefore have support between 14 and 47. Uyar also reports excluding a pile of 46 or more pebbles by exact computation. [Uyar, §3](https://aliuyar.dev/papers/math/graham-pebbling-lemke.pdf?v=8ed26c31)

The retained-core gate at commit `e7c1a38` verified 30 modules, 123 named results, 31 concrete move plans and source integrity in 2,258.42 seconds.

The weighted-cover and gathered-layer gate verified 30 modules, 134 named results, 31 concrete move plans and source integrity in 2,990.01 seconds.

The gate at `95266ba` verified 31 modules, 151 named results, 31 concrete support-six move plans, and source integrity in 876.55 seconds. The subsequent fixed-hole correction to the excess counter matched SAT assumptions against exact mass and support on 480 profiles, including 240 with the antipode constrained to be empty. The original threshold-20 input retains its bit-for-bit reproducibility when the antipodal cap is absent.

## Common thresholds for parity potentials

For positive integer weights choose a power of two N at least their maximum.
For each integer j from 0 through N−1 replace every weight w by the least
power of two R(w) satisfying (N+j)R(w) ≥ Nw, using the same j throughout.
For b ≤ w < 2b with b a power of two, exactly (w−b)N/b choices give 2b,
and the others give b. Thus the mean is w. Monotonicity and the implication
y ≤ 2x ⇒ R(y) ≤ 2R(x) preserve the edge inequalities.

At a nonroot vertex take x to be the least weight in its closed neighborhood
and y its own weight. The cheapest feasible odd coefficient is 2(y−x).
After rounding it becomes 2(R(y)−R(x)), either zero or R(y), with mean
exactly 2(y−x). At an empty root maximize the odd coefficient to its weight.
An occupied root cannot give a strict obstruction. Thus for any fixed stock
the mean of the optimized root coefficient minus the rounded potential is
the original optimized gap. A positive gap survives at some threshold.
Conversely these dyadic certificates are themselves parity certificates.
This reduces the search for strict obstructions to integer heights, including
for nonseparable weights on Cartesian products. It does not imply that
every unsolvable configuration has such a certificate.

The exact Python test checks 255 means, 5,716 ordered local comparisons
with the closed-neighborhood minimum, and 5,135 strict gaps among all
weights 1 through 8 satisfying the edge constraints and all stocks 0 through
3 per site on a rooted four-cycle. These are finite tests of the argument.

Lean checked the exact mean identity, preservation of the factor-two
edge bound and strict linear separation in Dyadic.lean. In dyadic_gap
use y for the weights, x for the closed-neighborhood minima, b for twice
the ceiling halves and a for twice the odd remainders. This moves the
subtracted part of the odd cost to the other side of the inequality.
The four named lemmas passed isolated warning and axiom checks on
4.37.0-rc1. Application to the graph-specific parity potential above
is a mathematical argument. The cumulative gate includes the new module.

## Exact cut test for the entire parity family

Normalize rounded heights by subtracting their minimum. For a root r of
height d and a zero z, write l(v) for the least height in the closed
neighborhood of v. A vertex is active if l(v) < h(v). At an active vertex
the optimized odd coefficient equals the full dyadic weight. Elsewhere
at most one pebble escapes the cost. An empty target contributes no such
free pebble. Thus a strict obstruction with p pebbles requires

    p + |active ∪ {r}| < |V| + 2^d.

At d = 0 this is impossible for p ≥ |V|. At d positive **one extra
unit is essential**. The optimized potential is even because all pair
costs and all optimized odd costs are even. The target value 2^d is
even too, so a strict gap is at least two. Consequently

    p + |active ∪ {r}| + 1 < |V| + 2^d.

The earlier non-strict cut criterion alone would have required one
additional active vertex at equality. The strengthened Lean theorem
parity_of_sharp_cuts supplies exactly this correction.
For d positive, truncate both
heights and minima at d, which can only decrease the active set. The
following construction also works if l is merely a lower bound on the
closed neighborhood with h ≤ l+1. Create threshold nodes H(v,i), L(v,i)
for 1 ≤ i ≤ d. The source is H(r,d) and the sink H(z,1). Give each
H(v,i) → L(v,i) capacity one. Give all the following implications capacity
|V|+1.

* L(v,i) implies H(u,i) for u in the closed neighborhood of v.
* H(v,i) implies L(v,i−1) for i > 1.

The true thresholds form a cut costing exactly the active count. Conversely
a cut costing at most |V| respects the implications, which force initial
segments for both node types. It gives a height with at most that many
active sites. The checker constructs an integer flow, checks capacity and
conservation, and separately verifies an attaining height on the graph.
No optimizer or floating point arithmetic is required.

Over all ordered root and zero pairs and positive d through their distance,
the six products have 68,096 cases. Minimum active counts by d are

| Product | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| 00 | 1 | 5 | 10 | 23 | 40 | 63 |
| 01 | 1 | 5 | 9 | 22 | 38 | 63 |
| 02 | 1 | 5 | 10 | 23 | 40 | 63 |
| 11 | 1 | 5 | 9 | 21 | 38 | 63 |
| 12 | 1 | 5 | 9 | 23 | 38 | 63 |
| 22 | 1 | 5 | 11 | 23 | 41 | 63 |

Each entry is at least 2^d−1. Thus no positive integer parity potential
of the specified family detects a 64-pebble failure on any of these products.
The conclusion extends to spanning supergraphs since the new edges only
restrict the coefficients. This is a limitation of these certificates.
It leaves reachability open. The finite flow checks are exact Python.
Lean checked the conditional implication parity_of_sharp_cuts directly
for parityPotential, including independent odd coefficients and the empty
root, with only the three standard axioms. The finite network translation
and the graph-specific premises have not been replayed in Lean.

## Passing the parity test with an arbitrary partner

Write A(m) for the number of vertices having a neighbor of smaller
height, and B(k) = 2^k−1 for natural k. Use truncated subtraction. Consider
the following condition on H for every nonnegative integer 1-Lipschitz
height m with minimum zero, every target t and every natural d.

    A(m) + Σ_y B(d − dist(t,y) − m(y)) ≥ B(d).                 (C)

This is a finite test. With diameter D all shifts dist(t,y)+m(y) are
at most 2D. Above d = 2D the left side doubles and gains |H|−A(m),
at least one, so induction applies. At zero the inequality is automatic.
The standalone exact check column_heights.py enumerates 23,496 profiles
and 1,259,346 target and height cases. It verifies (C) for the three
eight-vertex minimal Lemke graphs and the 19 spanning representatives of
the 306 nine-vertex graphs. Extra edges preserve (C) by restricting heights,
increasing active counts and reducing distances.

**Product closure.** Suppose G and H satisfy (C). Given a product height
f, let m(y) be the minimum of f on column y. This is 1-Lipschitz and has
minimum zero. Within y use f(x,y)−m(y) as a G height. All its active
sites are active in the product. Whenever m(y) has a lower neighbor m(z),
take x attaining the minimum at z. Then f(x,y)=m(y) by the edge bound,
so (x,y) is an additional active site, distinct from the horizontally
active ones. Apply (C) in each G column with target r and parameter
d−dist(t,y)−m(y). The summands become exactly the product summands
because distances add. Summing, including the extra A(m) sites, and
applying (C) on H proves (C) on the product.

**Arbitrary partner.** Now let G be any connected graph on g vertices
with sufficient bound p. For a normalized product height f with
f(r,t)=d use the same minima m. Column y has maximum at least
d−dist(t,y). Its horizontal active count plus p−g is therefore at least
B(d−dist(t,y)−m(y)) by terminal_piles_lower_bound applied within
that column at a maximum, marking all sites with no lower neighbor.
For a constant column use p ≥ g. Counting the extra vertical sites as
above and using (C) gives

    A(f) + |H|(p−g) ≥ B(d).

Thus the cut premise of parity_of_sharp_cuts holds at p|H| since every
active vertex has its proposed lower height strictly below its height.
No strict positive-weight parity obstruction exists at the Graham threshold
for G times any finite product of these Lemke factors. This follows even
though the partner need not have the two-pebbling property. Lean now checks this deduction in partner_parity, with an explicit
walk bound for the distance function and a sufficient bound expressed
as the order plus a natural excess. The finite inputs are Python-verified. They do not imply that
passing the parity test guarantees a legal solution.

Lean now verifies the closure proof as column_product in ColumnHeights.lean.
The two functions h and l encode heights and lower bounds on neighborhood
minima, so the count is the sum of h−l. Taking the largest possible l
minimizes this count and gives exactly A(h). Distances are explicit functions
and the conclusion uses their sum. The isolated compilation treated warnings
as errors and the theorem audit reported only the three standard axioms.
The ongoing cumulative gate predates this standalone proof.

## Thirteen marked sites with an antipodal reserve

On the original square, 44 pebbles at (5,5) and one at each of ANY 13
other sites distinct from (2,2) suffice to reach (2,2). This uses only
57 pebbles. For 64 pebbles it excludes all failures with at least 44 at
the antipode by the previous support-through-13 result. The new search
does not depend on the earlier support enumeration for the 57-pebble claim.

Every site is on a shortest path between these endpoints. A packet at
depth j from the root costs 64 / 2^j from the antipode. On a rooted
geodesic tree, process the vertices from deepest first. At v add one
full-price rebate if v is marked. The other offers have already arrived
at v from disjoint child subtrees. Pair offers at v, in descending order,
completing an odd list with a zero rebate bought at full price at v.
Each pair moves to the parent as one offer with the sum of its rebates.
No initial marked pebble funds two offers. Payment paths may overlap
because they use separate stocks at the antipode. A single offer at
the target with rebate at least 20 proves the result. No optimality
assumption on pairings or trees is needed.

The exact checker antipode_trees.py validates parent edges, layer order
and symmetries, then runs the C++ integer census. Use the lexicographically
largest marked set in each orbit. A first adverse comparison for a
partial set remains adverse, since the offending zero precedes a marked
site and all future sites come later. A solved subset prunes every
extension. A site whose full rebate already suffices needs no search.
The census visited 646,098 states and tested 1,409,094 candidate additions.
Of these states 3,683 complete sets needed the extended list of 500 trees.
There were zero unresolved sets. The finite coverage is computational.
Lean checked tree_offer_sound and tree_offer_solves with warnings fatal
and the three standard axioms. These certify the legal move rule, including
the requirement to pair two offers at the SAME site before sending.
The enumerator and the individual tree choices are outside the Lean proof.

The next run strengthens 44 to **42** on the same 13 arbitrary marked
sites. At required saving 22 the search visited 4,192,720 states and
tested 11,795,435 candidate additions. All 67,788 sets submitted to the
longer tree list were solved. The checked 55-pebble statement implies
that any 64-pebble failure at (2,2) with support at least 14 has at
most 41 pebbles at (5,5). Smaller supports are already covered.

For targets (2,5) and (5,5), **40 at the antipode plus 13 arbitrary
marked sites** suffice. The antipodes are (5,2) and (2,2), respectively.
The two runs visited 4,730,151 and 935,157 states, respectively. At
(2,5) the 500 fixed trees left 15 sets. Each is resolved by a separate
legal move sequence in antipode_plans.json. The checker independently
reconstructs the 53-pebble stock from the exact residual mask, checks
every source pair and edge, and requires a pebble at the target. Each
integer move encodes 64 times its source plus its destination. At (5,5)
there were no residual sets. Interchanging the axes also covers (5,2).

Lean independently replayed all 15 residual plans for (2,5).
antipode_declarations groups the moves by directed edge in decreasing
source depth and emits lemkePlanAccepts examples. With warnings treated
as errors, all 15 examples reduced to true by kernel computation.
lemke_encoded_plan_solves converts acceptance to ordinary reachability.
This replay certifies these placements individually. The orbit and tree
coverage still use exact computation outside Lean.

## A characterization of the column inequality in diameter two

For fixed m,t put k=A(m)+1 and s(v)=dist(t,v)+m(v). Condition (C)
for these data is equivalent to the sum of the k largest values
2^(−s(v)) being at least one. Indeed, if the sum is at least one,
multiply by 2^d and bound each term by 1+B(d−s(v)). For necessity
take d equal to the kth smallest shift. Every positive B term is then
represented among those k sites, so their scaled sum is at least 2^d.
There is always a minimum site, so k does not exceed the order.
Lean proves sufficiency after clearing denominators in column_witness.

For a connected graph of diameter at most two, (C) holds exactly when
there is no cut vertex. In fact a cut vertex x in any connected graph
gives a failure. Give x and one component of its deletion height one
and the rest height zero. Only x is active. For a target t in the chosen
component the largest weight is one half and the next at most one quarter.

Conversely let z have height zero. At a target of height zero take just t.
If t and z are adjacent take both. Otherwise let x be a common neighbor.
If x has height zero take t and x. In the remaining cases x has height
one and is active. A path from t to z avoiding x contains another active
vertex of height one. If t has height one, t,x,z suffice with weights
one half, one quarter, one quarter. If t has height two, t is also active,
so we can afford four sites. Each of t,x,z contributes one quarter.
A second common neighbor or any other neighbor of t of height at most
one finishes the proof. Otherwise take another neighbor a of t and another
neighbor b of z, which exist by the avoiding path. They are distinct
because x is the unique common neighbor. Both contribute at least one
eighth. Moreover a has height two and is active by a path of length two
to z. This fourth active vertex permits all five sites.

The graph argument is a mathematical proof. The finite checker
column_witness.py verifies the construction on every eligible labeled
graph of orders two through five, with 49,813 target and height cases.
Combined with product closure this gives parity exclusion with an arbitrary
partner and any product of such factors and the verified Lemke factors.

## Forty antipodal pebbles at (2,2)

The 40-plus-13 result also holds at (2,2), so it now covers every root
of eccentricity six. The final (2,2) run visited 11,013,608 states and
tested 25,654,451 candidate additions. It checked 657,105 complete sets
against the longer tree list. For the remaining 271 sets the stored plans
passed exact move replay. One set, mask 5832250475075862528, was solved
by an unrestricted route costing just 38 antipodal pebbles. Its stored
moves are retained in order because some are not geodesic. The result
excludes antipodal stock at least 40 at all eccentricity-six roots of
a 64-pebble failure by combining this proof with support through 13.
The new tree results use no outside upper bound.

## Reducing the reserve at (5,5)

At (5,5) only **38** pebbles at (2,2) and 13 arbitrary other
occupied sites distinct from the target and source are required.
The completed census for saving 26 visited 13,459,671 states, tested
46,344,101 additions, and checked 91,329 terminal subsets. The 23
residual placements are included in antipode_plans.json. Independent
Python replay checked their legal moves. With the previous small-support
results this reduces the allowed stock at (2,2) in a 64-pebble failure
at (5,5) to at most 37.

The cumulative build now includes the separate column, witness, assembly
and purchase proofs and all 309 antipodal move checks. The new replay
orders moves by the dependencies of the directed move graph. Acyclicity
is checked before batching, so all incoming moves precede outgoing moves
at a vertex, including for an edge within a distance layer. The full
gate must complete before claiming cumulative certification.

## Complete source prices and an exact lateral-move gap

Fix any source a and stock C. An assembly is a binary tree whose leaves
are initial pebbles. Two outputs at u can be combined to give one output
at a neighbor. Lean proves both directions of assembly_iff_solvable.
For the reverse direction pull a tree back across one legal move. If a
leaf at the destination is used, substitute two leaves at the source
joined by that move. Otherwise the tree remains affordable.

For each off-source substock D and destination v, store a natural price
P(D,v) bounded above by C(a)+1. Require P(0,a) ≤ 1, zero cost at each
available off-source singleton, and for every edge uv and every affordable
sum of off-source leaf multisets,

    P(A+B,v) ≤ P(A,u) + P(B,u).

Every assembly costs at least the price indexed by its exact off-source
leaves, by induction. Conversely the minimum number of source leaves in
such an assembly, capped by the sentinel C(a)+1 even for unreachable
entries, is itself a valid table. Thus a placement fails exactly when
one table has P(D,r)>C(a) at every affordable D. The theorem
solvable_iff_reserve_prices in ReservePrice.lean checks this equivalence
without finiteness or connectivity assumptions. This and reserve_price_lower
passed isolated kernel checks with warnings fatal and only the standard
three axioms. The finite interpretation only needs entries on the box
0 ≤ D ≤ away(a,C).

For source 36 and target 9 (zero-based row-major labels), mark precisely
the bits of 5832250475075862528 and place one pebble on each. The minimum
reserve is **38**, rising to **42** if edges between equal target distances
are removed, even when moves increasing distance are permitted. In
particular, the 53-pebble instance with reserve 40 genuinely requires
at least one lateral move. This is below the conjectured threshold.

Run reserve_price.py to reproduce both exact checks. The optimizer first
splits each nonempty mark mask into two proper disjoint parts. It then
relaxes moves that use a second input paid entirely from the source.
A separate verification pass checks the initial entries and all 3^13
ordered disjoint splits at all vertices against the maximum destination
cost on allowed edges. Prices capped at 65 can also be truncated to any
smaller positive sentinel, since truncation preserves these inequalities.
The minimum over all masks gives the lower bound. Python independently
replays 49 moves in each graph at the matching upper bound. The tables
are computational certificates, not kernel replays.

## Every target can require a lateral move at mass 64

For each of the 64 targets r of the original square there is a 64-pebble
placement that admits no strictly distance-decreasing solution but has a
solution with exactly one lateral move and no increasing move. In particular
a proof restricted to greedy routes cannot settle even one of these targets.

Let a be at distance k from r, and I the vertices lying on shortest paths
from a to r. Put 2^k−2 pebbles at a, leave the rest of I empty and put
singletons outside I to bring the total to 64. A decreasing edge leaving
a vertex in I stays in I. Consequently the outside singletons can never
move in a greedy solution. Inside I use weights 2^(k−distance to r).
The initial weight is two short and no decreasing move increases it.
Lean checks this invariant in descending_obstruction.

The checker greedy_gap.py finds a detour a,x,y,z. The first step is
lateral, the next two decrease distance, x and y are outside I and
marked, and z is in I. The three moves therefore cost just two pebbles
at a and leave one at z. The remaining 2^k−4 at a supply 2^(k−2)−1
more at z along a shortest two-edge path. Their union reaches r.
The chosen k values are three at one root, four at 36 and five at 27.
The checker verifies the geometry, weight inequalities and exact stocks
at all roots. Lean separately accepted all 64 generated detour plans via
lemkePlanAccepts and audited the invariant with the three standard axioms.

### Clique compression with a local two-pebble threshold

Standalone Lean checked ConnectedClique.lean with warnings as errors.
Write g for the base order, p=g+d for a sufficient size and n for the
clique order. Suppose g+2 pebbles on more than g-k occupied vertices
suffice for two at the root (DenseDouble assumes all larger masses too).
Then a sufficient product size is

    max(p+(n-1)g, 2p-1+(n-1)(g-k))    for 0 ≤ k ≤ g.

In particular Graham follows for n≥1 if (n-1)k+nd+1 ≥ g+2d and the
hypothesis holds at every root. For d=0 the order lower bound matches.

Let B count all pairs, b_i pairs and o_i odd sites in layer i. Compressing
to i gives B+b_i+o_i with support at least o_i. In a failing configuration
the target compression has size below p. If every other layer has
b_i+o_i ≤ g, adding these contributions proves the first bound. Otherwise
a violating layer forces B>k, since for B≤k it would have o_i>g-k and
compression size at least g+2. Now every donor must have o_i≤g-k, or
its compression delivers two and a final horizontal move solves. Doubling
the target compression and adding donor odd counts proves the second bound.

### Dense routing via fans

DenseFan.lean proves DenseFan.double. The two new standalone Lean results
DenseFan.double and graham_dense_clique passed the standard three-axiom audit.
With an occupied root, preserve its singleton and route a pair through the
support. With an empty root, mass g+2 forces two pairs since otherwise one
triple and g-2 singletons give at most g+1. The fan routes both pairs.

The following implication uses the classical vertex version of Menger's
theorem on paper. For a k-connected graph (1 ≤ k < g), deleting fewer than
k vertices leaves a connected graph. If the root is absent from the support,
delete only the other missing sites, at most k-2. The remaining graph is
2-connected. For distinct sources add a new vertex adjacent to both, then
take two internally disjoint paths from it to the root and remove their
initial edges. For equal sources take two internally disjoint paths to the
root, repeating the direct edge when adjacent. This gives exactly DenseFan.
Thus for a Class 0 k-connected base the clique product is Class 0 whenever
(n-1)k ≥ g-1. The connectivity implication remains outside Lean.

Independent Python enumeration with dense_fan.py checked all 771 connected
labelled graphs of orders 2 through 5 at their maximum connectivity,
11299 rooted supports and 24260 ordered source pairs for absent roots.

### Exact clique products from common neighbors

CodegreeClique.lean proves codegree_clique_exact with only the standard
three axioms in standalone Lean. Suppose each distinct nonadjacent pair
has at least k common neighbors, 2 ≤ k ≤ g. For (n-1)k ≥ g-1 the product
with K_n has pebbling number exactly gn. No Menger or base solvability
hypothesis remains in this statement.

In a failed base placement the root is empty. A pile of size at least
two must be nonadjacent to the root, has size at most three and charges
all its common neighbors with the root. Each charged site must be empty
and no site can receive two charges. Summation pays for every excess
above one and leaves the root deficit. For the fan, when the root is
empty, choose a first route avoiding the second source as intermediate,
then a second route avoiding the first route's final neighbor. Always
take direct edges when available. This prevents the second intermediate
from coinciding with the first source as well.

### Removing the clique order restriction

CheapClique.lean proves common_two_all_cliques for every nonempty finite
clique. Each nonedge of the nonempty base must have two common neighbors.
Standalone Lean audited the conclusion with only the three standard axioms.
This is a formal specialization related to the known odd-two-pebbling
route for complete multipartite factors, with no claim of literature priority.

More generally suppose p ≥ g, each placement of size at least p contains
a solving subconfiguration of mass at most k+2, and DenseDouble holds at
k. A donor of ceiling cost above p has mass plus odd count at least 2p+2.
If its mass is at least p+k+2, pay for one solution and solve again on the
remainder. Otherwise it has more than g-k occupied sites and mass at least
g+2. Either case delivers two. Thus each failed donor has ceiling cost at
most p, leaving at least p after target compression at total mass np.
For two common neighbors the charging proof now exhibits a witness using
at most four pebbles. Together with the fan construction this gives k=2.

### Arbitrary partners with sufficient excess

CheapPartner.lean proves cheap_partner. If every placement of size at
least p has a solving subconfiguration of size at most c at each root,
and H has order h and sufficient size q, the product has sufficient size

    (p-1)h + c(q-1) + 1.

Extract disjoint witnesses in each fiber until fewer than p remain. If
the resulting credits total at least q, independent_fiber_delivery solves.
Otherwise the witnesses cost at most c(q-1) altogether. The codegree
family takes p=g and c=4. For actual positive pebbling numbers this
proves Graham whenever (g-4)(q-h) ≥ 3(h-1), without a connectivity or
two-pebbling assumption on the partner beyond its sufficient size.
Standalone Lean audited codegree_partner with the three standard axioms.

### Minimum reserve census for archived residuals

reserve_census.py recomputed every split inequality and replayed an
optimal route for each of the 309 masks in the archived sets. The exact
Python/C++ counts by minimum source mass are below. These histograms
concern only the residual masks from each specified tree search.

| root / gap | 28 | 30 | 32 | 34 | 36 | 38 |
| --- | --- | --- | --- | --- | --- | --- |
| 9 / 24 | 0 | 13 | 23 | 88 | 120 | 27 |
| 12 / 24 | 0 | 1 | 2 | 11 | 1 | 0 |
| 36 / 26 | 4 | 8 | 7 | 4 | 0 | 0 |

The 27 masks in the last column rule out a universal reserve below 38
at root 9 for thirteen marks. Establishing sufficiency at 38 also needs
coverage of the sets pruned earlier at reserve 40.

### Compressing into a donor of a minimum-order counterexample

DonorCompression.lean proves clique_small_of_double and dense_clique_reduction.
Write p=g+d. Assume mass p+c always delivers two at the base root and
DenseDouble holds at k. Then it suffices to verify order one and the
clique orders n≥2 satisfying

    (n-1)(k+d+1) + 2 ≤ c.

Indeed remove a donor of ceiling cost at most p by the retained-layer
lemma. Minimality thus makes every donor cost at least p+1. It cannot
deliver two, so at least k sites are empty (its mass is at least g+2).
Hence each donor has at least k+d+1 pairs. Compress into any donor.
It receives the global pair count plus its own ceiling cost. This must
stay below p+c or one last horizontal move solves. The bound follows.
For example k=3,d=0,c=8 leaves only orders one and two, independently
of the order of the base. The hypotheses are local to a root.
Standalone Lean audited dense_clique_reduction with the standard axioms.

### Supplemental proof audit and final neighbors

verify_frontier.py passed on the eight staged modules through
DonorCompression, rebuilding their dependencies in a fresh output directory,
checking all 20 named proofs, all 64 detours and source integrity. This is
separate from the cumulative verify_build.py run.

The subsequent standalone FinalNeighbor.lean proves final_hole. In a failed
clique product suppose one donor can produce a pair at z adjacent to the
base root. Any other donor that solves at the base root must be empty at z.
Indeed an assembly using z must at some stage have two at z. Sending one
from each donor to the target layer would solve. Otherwise the assembly
preserves any initial singleton at z. Send one to it from the first donor
and use the resulting pair to get a second pebble at the root. This again
solves. The standard three-axiom audit passed.

### A quadratic reduction for every clique product

QuadraticClique.lean proves quadratic_clique_reduction, with no hypothesis
beyond a rooted sufficient size p=g+d and the indicated small cases.
For each root, it suffices to check exact mass np for the positive orders

    (n-1)(n+d+1) ≤ g+d, equivalently n² + (n-2)d ≤ g+1.

In particular the largest necessary order for Class 0 is at most
floor(sqrt(g+1)). This is a reduction to small cases, not an assertion
that each larger individual order is independently settled.

Choose a minimum-order failure of exact mass. Each donor has ceiling
cost at least p+1. Its root is empty since reserving one there would
leave enough to solve again. Choose for each donor a final neighbor at
which it can assemble a pair. By final_unique these neighbors are distinct.
By final_hole each is vacant in all other donors. Fix a donor j. Send
one pebble from every other donor to its chosen site in j. DonorBonus.lean
proves the augmented layer still fails to deliver two, with unchanged pair
count and ceiling cost increased by n-2. Its root is still empty, so
its odd count is at most g-1. This forces at least n+d pairs in j. Each
original donor therefore costs at least p+1+n+d in total mass. Summing
over n-1 donors proves the bound. Under DenseDouble at k the stronger
pair bound k+d+(n-2)+1 holds by quadratic_donor_pairs.

Standalone Lean checked both modules with warnings fatal and reported
only the standard axioms for both conclusions.

### A prism test with at most d+3 extra pebbles

PrismSeed.lean proves odd_core_seed_clique. Fix the base root, a sufficient
size p=g+d and a vector u of nonnegative integers summing to p+1. Put
B(x)=max(0,2u(x)-1). Only when B fails to deliver two must one check a
prism. Place B in the donor and add arbitrary pebbles in either layer
totalling at least min(d+3,2p-|B|), interpreting subtraction in naturals.
If all these tests solve in the opposite layer, every clique order follows.

Indeed a minimal failure with just one donor gives the 2p case. With two
or more donors, one can send at least n+d ≥ d+3 pairs from a different
donor to the target layer by universal_donor_pairs. The selected donor
remains intact. Restrict to that prism and extract B by shrinking the
vector of ceiling halves. This is conditional only on rooted base
sufficiency and the stated prism tests. The standalone Lean audit passed
with the standard three axioms.

### Exact prism extension thresholds

The standalone prism_seed.py check subdivides coordinate boxes in the
base mass and ceiling-unit spaces. Each successful lower witness covers
all larger stocks in the box. The recursive children cover all remaining
vectors, since at least one coordinate is strictly below the witness.
A failed upper corner is accepted as a candidate only at the exact budget.
The two runs used 20,178 boxes for the three eight-vertex graphs and
401,863 for the nineteen nine-vertex representatives, including base checks.

All four exceptional eight-vertex cores fail alone but solve after any
one extra pebble in either prism layer. Among 86 nine-vertex cores, 60
require one extra pebble for a uniform guarantee, 24 have exactly one
failing singleton extension and two have exactly two failing singleton
extensions. Every two-pebble extension solves. The check expands all
immediate successors of every failed state. Monotonicity discharges
successors of solved states. These thresholds are exact Python results.

### Mixed diameter-six targets at reserve 38

For either mixed target (2,5) or (5,2) in the original Lemke square,
38 pebbles at the opposite corner plus any thirteen marked sites away
from the endpoints suffice. The exact census for root 12 visited
31,589,430 states, tested 97,439,393 additions and reached 666,504
leaves. The remaining 1,148 masks all have legal plans in mixed_plans.json.
The mixed_reserve.py checker reruns the tree census, checks coverage,
replays these plans and validates the coordinate swap to root 33.
The recovered full census was checked against the rebuilt identical
binary and every residual plan was replayed in Python. Exhaustive tree
coverage is computational. No optimality at these two targets is claimed.

### A target mass bound for the prism test

PrismMass.lean proves quarter_prism_clique. In the second alternative of
prism_seed_clique, replace the target layer threshold d+3 by
ceil((g+3d+4)/4). The original alternative of total size at least 2p
remains. Thus one can take the larger of the two target thresholds.
Standalone Lean checked this conditional reduction with the three
standard axioms.

In a minimum failure of order n≥3, let m=n-1, B be the donor pair total
and t the target mass. By donor_bonus, adding m-1 distinct singletons to
any one donor leaves its pair count unchanged and its root empty. Thus
each donor with b pairs has mass at most 2b+g-m. Summation gives

    2B + t ≥ g + nd + m².

Keep a donor with minimum pair count b and compress the other donors to
the target. The retained target size t+B-b is at least t+B/2. This
retained prism must fail, yet four times its target mass is at least
g+nd+m² ≥ g+3d+4. This proves the reduction, including arbitrary
nonnegative d and a single specified root.

### Rooted products at any universal partner vertex

PrismCenter.lean proves odd_core_seed_center. Fix a universal vertex t
in a finite partner H. No edges within its other layers are required.
If the base root has sufficient size p=g+d, the odd-core prism tests
with threshold min(d+2,2p-|B|) suffice for the bound p|H| at (r,t).
The subtraction is truncated at zero. Standalone Lean checked the
conditional theorem with only the standard axioms.

Deleting a cheap donor preserves universality of the target vertex in
the induced partner. At minimum order each donor has ceiling cost at least
p+1. It fails to deliver two, so its root is empty, and it has at most
g-1 odd sites. Hence it has at least d+2 pairs. If two donors exist,
send these pairs from one to the target, leaving the other intact for
the prism. With only one donor the full 2p threshold applies.

In particular the Python results in prism_seed.py imply the rooted
order bound for all three eight-vertex and nineteen nine-vertex
representatives against every partner at a universal vertex. The
conclusion extends to their spanning supergraphs by monotonicity.
This does not settle nonuniversal targets in an arbitrary partner.

### A finite reduction for partners with a dominating neighborhood

CenterDonors.lean and GatewayCore.lean prove four_donors_solve and
gateway_core. Assume rooted base sufficiency p=g+d and the TwoSeed
condition that every donor of ceiling cost above p can solve in a
neighboring layer with arbitrary target stock of size at least d+2.
These are conditional Lean results with the standard three-axiom audit.

In the partner, take a set S of neighbors of the target t such that
every other vertex outside S and t has a neighbor in S. For any fixed
nonnegative surplus b, the size bound p|H|+b follows from the corresponding
bounds p|K|+b on induced subgraphs containing S and t of order ≤4|S|+1.
Indeed two expensive donors adjacent to a common s can deposit a pebble
there at the base root. Either the second can send it directly or it
supplies at least d+2 pairs to activate the first. Four expensive donors
give two independent deposits and solve through s. In failure retain
t, S and at most three expensive neighbors per member of S. The other
layers each cost at most p to remove.

For a leaf target in a star, choose the center alone. With b=p this
reduces the star bound at every order to stars of at most five vertices,
including the two-vertex core. This does not prove those remaining cases.

### Kernel proof for the original Lemke graph against every clique

Lean 4.37.0-rc1 accepted Pebbling.Box.original_all_cliques with warnings
fatal. Its axiom report contained only propext, Classical.choice and
Quot.sound. For the originalLemke definition and every finite nonempty
clique of order n it proves the exact pebbling number 8n. This supplies
a formal proof of a known mathematical result. In particular the base
and exceptional-profile premises for L0 are now kernel checked.

Generate AllEight.lean using python3 -X utf8 original_clique_certificate.py
with stdout redirected to the file. Its verified SHA-256 is
320c419004c82d422581d745cb377859fa08f97bb50ef157907ec4c3b07f4387.
Regeneration matched byte for byte. Compile after BoxCover.lean and
BoxRoutes.lean with the pinned Lean and project modules. This was a
standalone audit using cached project imports. The generated proof has
6,101 box lemmas. A box below budget is impossible. Otherwise a replayed
lower witness covers all dominating vectors, and one recursive child per
positive coordinate covers all remaining vectors. The only exceptional
upper corner at exact budget forces equality. All sixteen single-pebble
extensions of its prism stock have kernel-checked routes.

### Stars of all orders for the three eight-vertex representatives

For each of L0, L1 and L2, and every star H on n≥3 vertices,

    π(L □ H) ≤ 8(n+1) = π(L)π(H).

The argument below uses the exact Python premises in star_prism.py.
It is a mathematical deduction with computational premises. The full
star argument has not been checked in Lean. The upper bound also holds
for any partner containing a spanning star. Hence Graham follows there
whenever its pebbling number is at least n+1. Adding edges to the first
factor preserves this conclusion on the same eight vertices.

Fix the base root r. For stock D put e(D)=sum ceil(D(x)/2) and let
b(D) count pairs, so |D|=e(D)+b(D). A leaf donor with e>8 can deposit
one at r in the center using any one center pebble. Moreover, if it
cannot do so with the center empty, it equals a unique exceptional B
for this root, with mass 13, nine at one site x and four other singles.
Indeed shrink the vector of ceilings to sum nine and take its odd core.
If the core can deliver two internally, send one horizontally. For the
remaining cores the exact check proves that any one extra pebble in
either prism layer suffices. In particular an extra donor pebble also
suffices. Some roots have no exceptional core.

The center target follows from odd_core_seed_center. For a leaf target
write T for its stock, C for the center. Start at exact mass 8(n+1).
If |T|≥8, solve within T. Remove each other leaf of ceiling cost ≤8,
sending its pairs into C. This loses at most eight per removed leaf.
With m other leaves remaining the total is at least 8(m+3). All m
donors are expensive. For m≥2 we
never need to trim any donor. Two independently funded center deposits
at r solve by one move to the target. All uses of independent routes
are justified by additivity, even if their walks overlap.

* For m≥3, if one donor deposits with the center empty, use two others
  for the next deposit. One supplies a pair to activate the other.
  Otherwise all are exceptional and one sends two of its four pairs
  to supply separate singletons for two other donors.
* For m=2, two center pebbles suffice. If there is exactly one, the
  donors total at least 32 since |T|≤7. One has at least 16 and delivers
  two internally by splitting into two stocks of eight. Use the center
  pebble for the other. With no center pebbles the donors total at least
  33. Unless both deposit independently, one is exceptional of mass 13,
  so the other has at least 20. Reserve a pair from it to seed the
  exceptional donor, retaining at least 16 for its own deposit.
* For m=0, the target and center solve by the prism bound at 16, which
  follows by compressing a cheap donor or applying the core check.
* For m=1 write D for the only donor. Trim the combined placement to
  exactly 32. If e(D)≤16, send all its pairs to the center, leaving at
  least 16 in the target prism. Otherwise b(D)≥e(D)-8≥9. Extract any
  eight pairs. Their sixteen pebbles fund one center deposit. The
  remainder D' has e(D')=e(D)-8≥9. It funds another deposit unless
  D'=B, C is empty and T has no pair (a target pair can seed C).

  In a failure this last conclusion holds for every extraction. The
  original pairs must therefore all be at the same site x. Indeed if
  two sites have pairs, choose one pair at each and seven further pairs
  avoiding those two. Replacing the eighth extracted pair by the other
  gives two distinct remainders, contradicting uniqueness. B has four
  pairs at x. Thus D has twelve pairs all at x and mass 29. The target
  has three singles. Instead send all twelve pairs to x in the center.
  The exact checker solves this prism for all 56 target triples at
  each of the four exceptional graph/root combinations.

Finally a star needs at least n+1 pebbles at a leaf. Put three on a
different leaf and one on each other leaf except the target. The only
possible first move leaves no pair. For the upper bound, with n+1
pebbles and an empty target, the center stock plus the pairs available
from the other n-2 leaves is at least two. The center target is easier
by the same count. Thus its pebbling number is exactly n+1.

### A four-unit saving from one marked vertex

IntervalSavings.lean proves marked_walk_saving and four_short_mark in
standalone Lean with only the standard three axioms. On a route from x
through y to r of lengths a and b, with y different from x, one initial
pebble at y replaces exactly one purchase of cost 2^a at x in the direct
routing construction. In particular a source budget four below 2^(a+b)
suffices for a≥2. The two walks need not have disjoint interiors.

### Nine-vertex representatives against stars of every order

The same star inequality holds for the 19 nine-vertex representatives
and hence the 306 spanning supergraphs verified by representatives().
This is a written proof using exact Python premises from nine_star.py.
That checker repeated the 401,863-box census over 171 roots. There are
86 exceptional cores B of mass 14 with four pairs. Each solves in the
neighboring layer with one additional pebble anywhere in the donor,
or two anywhere in the neighboring layer. For each B the checker also
records precisely which singleton positions in the neighboring layer
fail. Thus any expensive donor failing to make one center deposit on
its own is exactly B.

Use the preceding star notation with p=9. The center and m=0 cases
follow by the universal target and prism tests. For m≥3, if one donor
deposits unaided, two others fund the second deposit. Either one also
deposits unaided or one sends two of its four pairs to activate the
other. If none deposits unaided, one donor sends four pairs to the
center, two for each of two other donors.

For m=2 there are at least 45 pebbles, with at most eight in T.
Two unaided deposits solve. Two exceptional donors leave at least nine
center pebbles, more than the four needed. With one exceptional donor,
two center pebbles suffice. If the center has c=0 or 1, the other
donor has at least 23-c. Reserve 2-c pairs to activate the exceptional
one, leaving at least 19+c for the other, which needs only 18.

For m=1 take exact mass 36. If e(D)≤18, compress into the center and
solve the remaining prism. Otherwise b(D)≥10. Remove any nine pairs,
funding one center deposit. The remaining donor still has e≥10, so
in a failure it must be one of the exceptional B for this root. This
holds for every such extraction. Consequently |D|=32, |T|+|C|=4,
and D has thirteen pairs with the same parity vector as B.

Group the exceptional cores by parity. Every site with an original
pair occurs in that group's pair supports since the pair can be among
the four retained. Enumerate the distributions of thirteen pairs on
this union. Every contained four-pair subdistribution must be in the
group. The check leaves 212 possibilities over all roots. For each
one intersect the failing singleton sets over all possible remainders.
If the center stock plus target pairs gives two seeds, the second
deposit is available. If it gives one, its site must belong to the
intersection. Enumerate every remaining T and C with T empty at r.
Instead of extracting nine pairs, send all thirteen to the center.
All 18,704 resulting prism tests solve by exact legal-move search.
This completes the cases for stars, and again gives the same bound
for any partner containing a spanning star.

### Arbitrary demand from one layer to the next

PrismDemand.lean establishes across_exception and across_large.
Write e for ceiling cost and b for pair count. Fix a sufficient size p.
Suppose every D with e(D)>p failing to send one pebble to the given root
of an empty adjacent layer satisfies e(D)=p+1, b(D)≥a, and has all its
pairs in S. For demand L≥1 and e(D)>Lp, a failure forces

    e(D)=Lp+1,    b(D)≥(L-1)p+a,    all pair sites in S.

For L≥2, at least p+1 pairs exist since b≥e-g. Withdraw any p pairs,
transfer them and solve once. The remaining stock fails at demand L-1.
The cost and pair count both drop by p. Each particular pair can be
spared in some withdrawal, proving containment by induction. If c<p
pebbles stacked at any site in S solve the base, then for L≥2 failure
also requires (L-1)p+a ≤ |S|(c-1). Otherwise withdraw c pairs at one
site and use the cheaper solution. The remaining ceiling cost is too
large for a failure at demand L-1. Standalone Lean accepted the proof
with only the standard axioms.

### All paths for the eight- and nine-vertex representatives

The following proof uses the computational premises of star_prism.py,
nine_star.py and path_profiles.py, together with the preceding demand
lemma. It yields Graham for every path with each representative and
the corresponding spanning supergraphs. The whole deduction has not
been formalized.

For a path of length l edges and base order p=8 or 9, prove the endpoint
bound p 2^l by induction. At length zero use base sufficiency, at one
the prism test and at two the star result. At length l≥3 put L=2^(l-1)
and take exact mass 2Lp. If the far layer D has e(D)≤Lp, transfer its
pairs one step, losing at most Lp, and use induction. Otherwise sending
L pebbles from D to the base root one layer nearer suffices by direct
routing. A failure must therefore meet across_exception. Here a=4
and S is the union of pair sites of the exceptional cores for this root.

For p=9, path_profiles.py checks that S is empty at 141 roots, has one
site at 16 and two sites at 14. Every such site is within distance three
of the root, so c=8 works. Since L≥4, (L-1)9+4>14, contrary to across_large.

For p=8, a failure requires the unique exceptional core at this root,
and all pairs are at its site x. Withdraw (L-1)8 pairs, serving L-1
pebbles in the next layer. The remaining stock must be exactly the
exceptional core, so D has mass 16L-3. The next layer must be empty
because any singleton there activates the remaining core. The other
layers have three pebbles in total. Two at (x,l-2), with the target
indexed zero, would provide the activating singleton. Thus some marked
site (v,j) with j≤l-2 differs from (x,l-2).

Now use the original stock differently. Move all 8L-4 pairs of D to
(x,l-1). For every v the checker verifies dist(x,v)+dist(v,r)=3.
Hence (v,j) lies on a shortest route to (r,0) of length l+2, at
least two steps from the new source. Its direct cost is 8L. The
four_short_mark lemma saves at least four, proving solvability.

An interior target splits the path into positive lengths a,b. If
neither side including the target layer reaches its endpoint threshold,
the total is strictly below p(2^a+2^b) ≤ p 2^(a+b). Thus all targets
are covered. The ordinary path pebbling number is 2^l, by the same
endpoint compression for a single-vertex base and the distance lower
bound from the opposite endpoint.

### Spiders at their center

For the same representatives and spanning supergraphs we obtain the
root-specific bound p times the rooted pebbling number of a spider at
its center. Only the reserve inequality in SpiderReserve.lean is newly
kernel checked. This deduction uses the preceding path result and finite
Python profile hypotheses.

For positive arm lengths h_i the scalar threshold is 1+Σ(2^h_i−1).
Placing 2^h_i−1 at each tip cannot reach the center (consider the first
arrival). Conversely one arm must meet its path threshold if the center
is empty. Induct on total length for the product. Zero or one arm is
already covered. If a tip layer C on an arm of length h has ceilingMass
at most Lp for L=2^(h−1), transfer its pairs and delete the tip. This
loses at most the threshold decrease Lp, including when h=1.

Otherwise every tip exceeds this cutoff. Failure precludes across at
demand L for each tip, since those pebbles could continue straight to
the root. Apply spider_reserve with k=L−1. Each tip alone has mass at
least 2Lp−4 and can deliver at least four arbitrary pebbles to the
center by independent straight transfers down its columns. Use one
arm for these four pebbles and a different arm for its tip stock.
Their combined stock on the latter path reaches its endpoint bound.
This proves the claim without any assumption about the number of arms.
It does not give the rooted bound at an arbitrary off-center vertex.

### Multiple central deliveries and off-center targets

Let R=1+Σ(2^h_i−1) and M=max({1}∪{2^h_i}). The bound for d≥1
simultaneous deliveries to (r,center) is p(R+(d−1)M).
This is a written deduction with the same computational hypotheses.

Induct on d and then total length. One delivery was proved above.
With no arms use d disjoint base blocks, and with one arm use d
disjoint endpoint path blocks. If a tip of scale 2a=2^h has
ceilingMass at most ap, shorten as before since M cannot increase.
If its mass is at least 2ap, use a path block of that size for
one delivery and induct at demand d−1 on the original spider.
If the tip alone can serve one delivery, use the entire tip and
shorten its arm. The threshold drops by at least p(a+M), enough.

Thus every tip is costly and fails alone. As in the single-demand
proof use two tips of scales 2a,2b to deliver one, consuming only
their initial stocks. Shorten both and reduce demand by one.
Their total cost is at most 2p(a+b) and the threshold drops by
at least p(a+b+M). Previously delivered pebbles can always be
held aside by additivity. This establishes the induction.

For any two distinct arms with scales A,M, the ordinary unrooted
pebbling number is at least AM+Σ_other(2^h_i−1). Target the A tip,
place AM−1 on the M tip and 2^h_i−1 on each other tip. No other arm
can first contribute to the center from its own stock. More precisely,
each such arm returns at most as many as were sent into it, by the
weight with values 2^(−distance to center). Hence excursions into
those arms can be omitted, and the remaining path fails by distance.

Consider a target b≥1 steps from the center on one arm, with c steps
beyond it. Set L=2^b, N=2^c. Let M be the largest other scale and
U the sum of scale minus one on all arms except these two. The
central subtree after removing the target arm needs p(LM+U) for L
deliveries, which suffice by direct routing. The b layers from the
center's neighbor through the target must have less than pL/2 in
failure by the path result. In particular their mass is ≤p(L−1).
If c>0 the c layers beyond the target have less than pN as well.
The inequality LM+N+(L−1) ≤ LNM proves Graham in this case.

If c=0 and two other scales M≥B are strictly larger than L, write
U=B−1+W. Then LM+(B−1)+(L−1) ≤ MB+(L−1), using B≥2L.
Apply the scalar lower bound with arms M,B and remaining contribution
L−1+W. This handles all such leaves. Leaves among the two largest
scales (including ties) still require an argument in general.

### Closing all spider leaves

In fact all spider leaves satisfy the rooted bound p(LM+U), even for
ties. This gives Graham for all spiders with the eight- and nine-vertex
representatives and their spanning supergraphs. The proof below uses
the computational path and profile premises above. SpiderLeaf.lean
checks the budget inequalities, not the whole graph argument.

Fix the target arm of scale L≥2. Induct on total length of the other
arms. With at most one other arm use the path bound. Otherwise let
R=1+Σ_other(scale−1)=M+U. The budget is p(R+(L−1)M).
Let Q include the entire target arm except the center.

If Q≥p, compress all other arms straight to the center. On an arm of
scale A, stock s yielding y central pebbles satisfies s+p ≤ A(y+p).
Indeed start with the tip as stock at scale one, then incorporate
each nearer layer z after moving the pairs of the current layer x.
The inequality x+z+p ≤ 2(y+p) holds for the resulting y by at most
p odd sites. Apply column_step, taking z=0 at the center. Thus if
Y is the new center total including its old stock, initial mass was
at most Q+MY+p(R−1). By compression, Q+Y≥pL and the target path solves.

Assume Q<p. Shorten any other tip of scale 2a if its ceilingMass is
at most ap. The threshold drops by at least ap even if M changes.
If a tip can serve one center delivery by itself, spend at most 2ap
on it, using a path block if necessary. Discard the tip and Q, hold
the delivery aside and apply the multiple-center result for L−1
on the shortened other arms. The threshold drops by at least
p(M+a), enough by credit. Then route L pebbles to the target.

Otherwise take two costly tips of scales 2a,2b. The first has at
least 2ap−4 by spider_reserve. The second can deliver four arbitrary
pebbles at center straight down columns. Select just four of those
outputs, each using exactly 2b initial pebbles. Together with at
most 2ap from the first tip this serves one center delivery by the
path bound. Shorten both arms, discard Q and proceed as before.
The threshold drops by at least p(M+a+b), enough by joint.
All deliveries using the shortened arms act on untouched stock.

For an interior target, delete the segment beyond it and apply this
leaf bound to the rest, or use the earlier interior argument.

### Caterpillars of arbitrary diameter

For the same representatives and spanning supergraphs, Graham holds
against every caterpillar (a tree whose non-leaves lie on a path).
This written deduction uses the preceding exact profile and path
results. SiblingReserve.lean checks the allocation and spare-pair
steps. The whole proof is not kernel certified.

First consider m≥2 donor leaves sharing a parent. Let B_i count pairs
in each, e_i=ceilingMass(D_i)−p>0, so B_i≥e_i. If Σe_i>kp,
they can supply k+1 pebbles at the base root in the parent layer.
Indeed designate i and allocate kp pairs with q_j≤e_j and q_i<e_i
by sibling_allocation. Send the pairs to the parent, partition them
into k blocks of p and solve each. If the remaining donor i cannot
supply a further delivery by itself, its positive excess makes it
exceptional. Therefore B_i=q_i+4 and e_i=q_i+1. In a failure this
argument applies to every designation. Thus B_j=e_j+3 for all j.
With any one designation, a different donor has at least three pairs
left by sibling_spare. Two of them give two arbitrary parent pebbles,
activating the exceptional donor. This proves the assertion.

Take a path indexed 0 through h with s extra leaves attached at
internal vertices. At target 0 the bound is p(2^h+s). Induct on the
order, using the path result if s=0. An extra leaf of ceilingMass
at most p can be compressed and deleted. This also works for the
last path vertex if it has a sibling, by exchanging their roles.
Put d=2^(h−1). If the m leaves at h−1 (including vertex h) have
total ceilingMass ≤p(d+m−1), compress and delete them all. This
leaves a path through h−1 with s−m+1 extras and exactly the required
budget or more. Otherwise for m≥2 the preceding result with k=d−1
gives d deliveries at h−1, solving by direct routing.

For m=1 the last layer has ceilingMass >dp. Unless it supplies d
deliveries at h−1, spider_reserve gives it mass ≥2dp−4. Take any
extra leaf attached at j. It has ceilingMass >p. If it cannot
serve one delivery at j, it supplies four arbitrary pebbles there
by spider_reserve at k=0, completing the path budget. If it can,
use the last layer for 2^j−1 further deliveries to j by disjoint
path blocks. Their cost is p(2^h−2^(h−j)), within the available
mass. This completes the one-sided induction.

Now take a diameter path of length H and s extra leaves. The scalar
number is at least 2^H+s by placing one on each extra leaf and
2^H−1 at the far endpoint. A leaf excursion cannot return more
than was sent in. For an internal path target splitting the diameter
into lengths a,b, use the two one-sided bounds, deleting cheap extras
at the target or using an expensive extra that delivers directly.
More explicitly, extras attached to the target can simply be treated
as separate one-edge sides, but their individual bounds cost 2p.
To avoid this loss, first remove all such leaves of ceilingMass ≤p.
If one remains, it either solves or is exceptional, of mass p+5.
Two remaining leaves solve by the sibling result. With just one,
the spare 5 is covered by the slack p(2^(a+b)−2^a−2^b) if either
length exceeds one. If both equal one the graph is a star.

For an extra leaf target attached at the split, if min(a,b)=1,
exchange it with the corresponding diameter endpoint. Otherwise
use the two paths starting at the target and continuing along each
side, assigning the other extras at the split to just one path.
Their one-sided budgets sum to p(2^(a+1)+2^(b+1)+s−1), at most
p(2^(a+b)+s) since a,b≥2. The overlap can only help this counting
argument. Thus every target is covered.

### Arbitrary tree partners

TREE_PRODUCT.md extends these arguments to every finite tree, at the
rooted threshold, via the deepest-leaf lemma. This is a written proof
conditioned on the finite profile and path inputs above. TreeQuota.lean
checks the deficit and spare-stock calculations. Running tree_check.py
independently checked 23,520 pruning subsets on the rooted shapes through
order eleven and 1,192,074 quota states. These checks do not constitute
Lean verification of the tree theorem.

The final section of TREE_PRODUCT.md gives the arbitrary-demand
extension and TreeCombine.lean checks the finite-set quota dichotomy.
Separately, Lean 4.37.0-rc1 accepted the 1,148 individual decision
proofs generated by mixed_reserve.declarations for target 12 with
reserve 38. Census completeness and coordinate exchange still rely
on computational verification outside Lean.

### Target 9 residual prefix

reserve_cover.py expands 937 move templates via support containment
and 72 target symmetries, then independently checks every individual
move from the actual stock on the first 10,000 residuals of the
13-mark, gap-26 census. This proves sufficiency of 38 for these
10,000 stocks by exact Python replay. The masks were compared in order
to the original capped output. This is only a prefix of 20,337.
The generator declarations(cert) uses each template's minimal marks.

TreeScalar.lean formalizes rooted shapes of arbitrary finite positive
branching, the recursive greedy mass/yield relation, its sharp scalar
threshold for every demand, and inequality (1) for arbitrary columns.
The identification of this recursive yield with optimal legal moves
on a graph remains the written argument in TREE_PRODUCT.md.

### Formal universal-target and clique results for all three bases

verify_frontier.py completed its expanded clean Lean audit of 17
staged modules, 61 named results and 64 detours, with input integrity
unchanged. For each of Graph0, Graph1 and Graph2, box_generate.py
generated and Lean checked the complete certificates giving
all_universal_targets and original_all_cliques. Thus a universal
partner target needs at most 8n and the product with any nonempty
finite clique has exact pebbling number 8n. These are kernel-checked
statements including the finite base cases. The separate catalogue
of spanning supergraphs still uses computational verification.

TreePrune.lean verifies (2) for all finite positive-height level
skeletons, with truncation defined recursively. TreeSaturation.lean
combines this identity with the column inequality to obtain the exact
spare-pair configuration and remaining mass in the tight branch case.
Both modules passed the pinned Lean checker with warnings fatal.

TreeMoves.lean now derives the greedy threshold via legal moves for
the recursive configuration type. The proof allows arbitrary edges
between siblings. The final section of TREE_PRODUCT.md uses this
observation to cover all connected block graph partners in the same
conditional product theorem, at all demands.

reserve_extend.py removes the census output cap in a temporary source
and checks the full target-nine counts, prefix order and direct replay.
The solver was tested on 100 stocks from an empty template collection,
finding 40 templates, and the validator rejected the truncated census.
Full enumeration is pending.

TREE_CRITERION.md generalizes the written tree proof to arbitrary
thresholds p≥8 under sparse failure hypotheses. It gives finite
path tests in the discounted and single full-interval cases.
TreeProfile.lean checks the half-threshold reserve, spare budget,
discounted cutoff, even activation and interval block arithmetic.

### Odd two-pebbling in the three prisms

Write O(p,r) for the condition that E(C)=Σ ceil(C_v/2)>p forces
two deliveries at r. The three 16-vertex prisms G_i □ K₂ satisfy
O(16,r) at every root. This is an exact computational result.
The matching ordinary pebbling number 16 follows from the separately
kernel-checked all-clique theorems.

Run python3 -X utf8 prism_square.py in this directory. The C++
enumerator and Python checker covered all 24 roots up to interchange
of layers, visiting 119,021,464 recursion nodes. For E>16 choose
a subvector u of the ceilings with sum 17. The original stock
dominates max(2u−1,0) coordinatewise. prism_square.cpp enumerates
these vectors by assigning coordinates in order. Once a partial
vector achieves two by straight transfers up a shortest-path tree,
all larger choices of that coordinate work too. Its bounded search
can only discard a vector by legal moves or another successful tree
transfer. Failed and timed-out searches are retained. There were
15,925,027 terminal tests and 531 residuals. For every residual
prism_price.cpp constructed a plan by partitioning the multiplicities
of the non-source sites between two delivery trees. Python replayed
each move against the actual graph, with no outstanding residuals.
No correctness assumption about the optimizer is needed.

OddClique.lean proves that rooted sufficiency at p and O(p,r) give
both rooted sufficiency and O at np for a clique of any order n.
For the second result choose a column with E>p. If it is the target
column, finish there. Otherwise keep ceiling mass p+1 by removing
pairs. This gives two there and hence one at the target. Compress
all other stock to the target layer, including the removed pairs.
Every unreserved non-target column loses at most p in ceiling units
and the reserved one loses p+1. Hence at least p pebbles arrive for
the second delivery. Lean checked both implications with only the
three standard axioms.

Iterating from any of the three prisms gives exact order and the
odd two-pebbling condition for its product with any finite sequence
of nonempty cliques. In particular this includes the original three
bases times any positive-dimensional hypercube, and gives exact
order 32 for their products with the four-cycle. These applications
use the computational prism premises. Extra edges in the base preserve
the conclusion. No claim of publication priority is intended.

ODD_TREE.md gives the written closure argument for iterated tree
and block graph factors under the odd condition. TreeExtract.lean,
TreePull.lean and TreeOddScalar.lean certify the scalar extraction,
repeated allocation and odd bound in the recursive model.

PrismResidual.lean certifies a reduction for odd two-pebbling in a
prism. In a failure with E(A)+E(D)=2p+1, for every extraction of
p−E(A) donor pairs Q and every reserved T≤A+Q with |T|≤B(A), the
residual donor has E=p+1 and cannot deliver even once with T at the
target side. This uses additivity and the rooted base threshold.
The checker used only the three standard axioms.

Lean also finished the individual decision proofs for the 937
target-nine templates in reserve9_prefix.json at their required
supports. Coverage by symmetry and expansion is computational.

### Nine-vertex prisms and the first nontrivial tree

PRISM_ODD.md explains the application of prism_residual. The
prism_nine.py check passed twice, including the final count guards.
At 171 roots it found 86 cores and checked 39,936 candidate prism
stocks. Of these, 10,518 needed more than the all-pairs transfer.
Splitting off five retained pairs reduced the final list to 502,
all solved by individually replayed two-delivery plans. Thus the
19 representative prisms and the 306 spanning supergraph prisms
have the odd condition at 18. This conclusion is computational.
The internal extension check first_tree.py also passed all 32
eight-vertex tests.

FIRST_TREE.md extends the odd condition to each of these families
and the eight-vertex bases after multiplication by any nontrivial
tree or connected block graph. It gives the product bound for
arbitrary sequences of these factors using ODD_TREE.md. The first
factor argument is a written proof with computational premises.

### Odd induction by legal Cartesian moves

TreeLayout.lean realizes any recursive tree shape along edges of a
partner H. Repeated vertex labels are allowed and loads then add.
TreeProductOdd.lean certifies product_odd. Given rooted base sufficiency
and the odd condition at p, for any such layout and column loads,
totalUnits > p·(waste+1) implies Produces in the actual Cartesian
product, with two at the prescribed base root over the layout root.
This includes the repeated extraction and child induction, not the
ordinary deepest-layer proof. The threshold refers to the given
layout. No equality between it and the pebbling number of an arbitrary
graph H is required or asserted.

### Ordinary tree yield

TreeYield.lean and TreeOrdinary.lean give a second proof for bases
with rooted sufficiency at p and the odd condition at p. Let w be
waste and M the height scale. After straight column transfers let B
be the resulting pair count. The proof constructs k pairs at the
prescribed product root with initial mass at most
B + p(w+M) + p(2M−1)k. If one delivery is impossible, the summed
child credits vanish. In that case initial mass is at most pw plus
the total column arrivals. At mass p(w+1) these arrivals suffice by
the base hypothesis. This applies to a load on the given layout,
without an assumption that the partner is itself a tree.

The standalone Lean checks passed with standard axioms. The expanded
frontier audit is separate from the previous 102-result audit.

### Sharp thirteen-mark reserve at the (2,2) target

In the original Lemke square 38 at (5,5) plus any thirteen distinct
singletons off the endpoints suffice to reach (2,2). The uncapped
gap-26 search visited 46,745,423 states, tested 132,012,343 additions
and examined 4,831,430 complete candidates. All 20,337 residuals
have now been replayed. The 937 prefix templates covered 16,781,
and 809 additional templates complete the cover. reserve_sharp.py
reproduces the census and checks each expanded plan from its own
actual stock. The existing lower-bound checker was rerun and gave
38 with lateral moves, 42 without them, for the archived obstruction.
Thus 38 is sharp, even though the stock has only 51 pebbles. The
exhaustive coverage and numeric lower bound are computational.
This also excludes all 64-pebble failures at this target with an
antipodal stack of at least 38, using the earlier small-support tests.
Together with the other three roots this gives a sharp uniform
worst-case reserve of 38 for the four diameter-six targets.

### Arbitrary demands and weighted rooted layouts

Lean checked TreeDemand, TreeRead and TreeTransfer. Under rooted
sufficiency p and the odd condition at p, any spanning layout that
visits each partner vertex exactly once gives a bound
p(w+1+kM) for k+1 deliveries, with w the waste of the shape and
M its height scale. The argument removes a subload with at most
M pebbles spent per straight arrival, using p arrivals for each
additional delivery. transfer_odd also transports the odd condition
to the partner at threshold p(w+1). Both conclusions quantify over
arbitrary configurations on the actual graph product.

For partial layouts with no repeated label, weighted_layout allows
nonnegative integer weights a_i. If each vertex is covered to weight
at least m, failure implies

    m |C| ≤ Σ a_i [p(w_i+1+kM_i)−1].

The strict integer saving is per layout. These checks used Lean
4.37.0-rc1 with warnings fatal and only the standard axioms. The
weighted result does not imply that suitable covers always exist.

### A rooted common-neighbor criterion

CommonGateway.lean, FourCycle.lean and GatewayProduct.lean are
standalone kernel checks. Suppose the base has rooted sufficiency
p and the odd condition at p. Each nonneighbor of t other than t
itself must have two distinct common neighbors with t. For every
pair of distinct such nonneighbors assume one neighbor of t is
adjacent to both. Then p times the partner order suffices at (r,t).

Two expensive nonneighbors would each deliver two internally and
send one to their common gateway. Thus there is at most one. Delete
the cheap nonneighbors through gateways. If a nonneighbor remains,
retain a four-cycle through it and t, deleting the other neighbors
into t unless they already solve. Two applications of the clique
bound solve the four-cycle. In particular this covers any complete
multipartite partner with at least two vertices outside each part.

### Two shared gateways

TWO_GATEWAYS.md derives odd closure when the same two neighbors
of the target work for all its nonneighbors. Lean checked
GatewayOdd.lean and GatewayBudget.lean, including the simultaneous
withdrawal allocation and legal moves for a reserved donor and
a receiving gateway. The overall proof is written. This permits
arbitrarily many complete multipartite factors with at least two
vertices outside each part, starting for example from the prisms.

### Removing pairwise overlap

ODD_CODEGREE.md proves the odd conclusion by a written incidence
argument. GatewayPatterns.lean checks numerical and injective
charging lemmas. The exact test gateway_patterns.py covers a
restricted subcase with pairwise intersecting neighborhoods of
two or three heavy donors on at most five gateways. It checked
1,946 systems and 11,313,364 boundary cases. The unrestricted
argument does not depend on this test.

GatewayCharge.lean and CodegreePartner.lean certify the ordinary
threshold np for every target t with at least two common neighbors
with each of its nonneighbors. No further common adjacency is
needed. The proof uses the rooted base threshold p and the rooted
odd condition at p. All standalone checks used the standard axioms.

### Exact products for two common neighbors

CodegreeExact.lean combines two_ways_product with the rooted base and
double-delivery theorems. For nonempty finite graphs in which every
nonadjacent distinct pair in each factor has at least two common
neighbors, the product pebbling number equals the product of the
orders. The lower bound uses order_le_sufficient. Both this equality
and the corresponding Graham inequality passed direct Lean checks
with only propext, Classical.choice and Quot.sound. This result
does not depend on the written odd closure proof.

### Exceptional far vertices

GatewayCover.lean allows a set F of far vertices assigned to gateways
adjacent to both the vertex and the target. The remaining far vertices
need two common neighbors with the target. The rooted threshold is
(n + |g(F)|)p. In a failure the assignment on heavy members is
injective by common_gateway. Each costs at most 2p by gateway_charge.
Transfer all of F and apply two_ways_product on the remaining layers.
Direct Lean verification passed with the standard three axioms.

### Matching leaf obstruction

LeafReserve.lean supplies the extra |g(F)| in the partner lower bound
if each used gateway has a representative leaf in F. Empty the target
and the chosen gateways, put three on each representative, one
elsewhere. Outside the representatives every entry stays at most one,
and each representative plus twice its gateway stays at most three.
Only a representative can move, and only into its own gateway.
Hence the target stays empty. The resulting leaf_cover_graham is
rooted at the specified target and requires the base odd condition.
Both proofs passed direct Lean checks. The separate completed
frontier audit covers 36 earlier modules, 128 results and 64 detours.

### Groups with a single exit

ExitReserve.lean extends the leaf obstruction to disjoint groups
whose only edges leaving each group go to its assigned gateway.
The invariant tracks every vertex with two or more pebbles. It lies
inside a group, holds at most three, has an empty gateway and is
the only such vertex in that group. A move may relocate that pair
but cannot split it. This gives the same lower bound, even if the
selected representatives have many neighbors. For the matching
rooted upper bound every group member must be adjacent to the exit,
and the ungrouped far vertices must have two gateways. Both the
lower bound and exit_cover_graham passed strict direct Lean checks.

### Exact census at target zero

gateway_census.py enumerated every labeled simple graph of orders
2 through 6 with all vertices within distance two of vertex zero.
It solves configurations recursively by all legal moves, quotienting
graphs by permutations within the two distance classes. For order 6
the bound n plus the number of distinct mandatory gateways was exact
in 7,264 double, 5,035 leaf and 845 additional single-exit cases.
The remaining 3,960 and 1,200 cases overestimate by one and two
respectively. The first gaps occur at order 5, including the pentagon
with threshold 5 and cover bound 7. These are Python checks of
single-graph rooted numbers, not product calculations.

### Removing a length-three ear at the target

EarTransfer.lean retains an arbitrary rooted core with threshold q.
For a path t-a-i-j with t,j retained and a,i the two omitted vertices,
send pairs from a to t and i to j. In a failure gateway_charge for i,a
bounds the combined loss by 2p. Thus q+2p suffices, even if j is far.
Applying this to the pentagon leaves a three-vertex path with bound
4p, yielding 6p. This improves the cover bound 7p but misses the
desired 5p. Both theorems passed strict direct Lean checks.
