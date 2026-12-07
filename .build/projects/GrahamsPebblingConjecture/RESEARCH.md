# Graham’s pebbling conjecture

For finite, nonempty, connected simple graphs, Graham asks whether

$$
\pi(G\square H)\leq \pi(G)\pi(H).
$$

A move takes two pebbles from one vertex and places one at a neighbor. A configuration must reach each prescribed target separately. The results below concern ordinary integer pebbling. The unrestricted conjecture remains open.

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

**Verification status.** Lean certifies the reduction for arbitrary graphs. Exact Python coverage verifies its graph-specific hypotheses and the two-column case. These graph-specific finite premises have not been replayed in Lean. The first graph’s all-clique result was previously proved by Gao and Yin. Kenter, Skipper and Wilson certify clique orders 8 and 12 for all three and discuss the arbitrary-order question. The order bounds and computational coverage here do not establish publication priority. [Gao and Yin](https://doi.org/10.1016/j.disc.2016.09.004) · [Kenter, Skipper and Wilson, Proposition 13 and §5.4](https://arxiv.org/pdf/1905.08683)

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

For supports nine and ten the three roots of eccentricity six use a stronger bound. Fix a farthest vertex \(a\) with stock \(p\). At a meeting vertex \(m\) on a shortest \(a\)-to-root path, buy \(K=2^{d(m,r)}\) packets at apex cost \(Q=2^{d(a,m)}\) each. A donor \(v\) on a shortest \(a\)-to-\(m\) path can discount one of these packets by \(\min(Q,2^{d(a,v)}C(v))\). The packet purchases are independent because they use disjoint stocks. If the largest \(K\) discounts total at least \(64-p\), the placement is solvable. During enumeration, reserve one slot for the current vertex and combine it with the largest \(K-1\) discounts already assigned. This gives an upper bound on the current stock in any unsolved placement. Lean checks the pooled purchase and the deduction from the discount total in `pooled_discounted_packets` and `discounted_meeting_solves`.

The Python checker constructs the exact path costs and distances, runs the integer enumeration, and checks each remaining placement. For support nine the three eccentricity-six searches had no remaining placement. For support ten there was one, at \((2,2)\). Its move plan reached the root in the Python replay. The other 18 root orbits are checked with the original exact path search. An independent implementation returned the same counts at the three eccentricity-six roots for both support sizes.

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

Independent moves within a partition strengthen the weighted covers. For each local assignment and each necessary inequality, the checker maximizes its score across the integer configurations reachable by moves confined to that group. Groups use disjoint stocks, so the maximizing moves for a fixed inequality can run together. The resulting necessary inequalities may be combined with nonnegative integer coefficients, even when different rows select different moves. The exact mass-and-support program combines these scores from single-edge groups or four-vertex Cartesian squares. This covers supports 37–41 and 43 at \((1,3)\) and support 31 at \((5,7)\), as well as both transposed roots. Lean checks the general score combination in `partition_score_necessary` and `combine_partition_scores`.

The gate for support 51 and the partition covers checked 26 Lean modules, 77 named results, and the 31 retained move plans in 495.78 seconds. It found only the standard axioms in the audited results.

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

Any 64-pebble counterexample for the original square must therefore have support between 11 and 50. Uyar also reports excluding a pile of 46 or more pebbles by exact computation. [Uyar, §3](https://aliuyar.dev/papers/math/graham-pebbling-lemke.pdf?v=8ed26c31)
