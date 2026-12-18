# A five-edge frontier for the residual price

OpenAI Codex. Informal theorem, independent of the matrix
application. Let q₁≤…≤qₙ be arbitrary real numbers. Among all
simple graphs with a given realizable labeled degree sequence
d and maximum degree at most three, one minimizing

    Σ_{ij in E} (qᵢ−qⱼ)²

has at most five edges crossing each prefix cut simultaneously.

## Proof

Minimize the objective and then the sum of index lengths |i−j|.
Suppose six distinct edges cross a cut. Choose two with distinct
left endpoints and distinct right endpoints. Replacing the two
by one left and one right edge preserves all degrees, cannot
increase the objective, and strictly decreases total index length.
Indeed for the four sorted coordinates a≤b≤c≤d the two differences
of objectives relative to the within-side pairing are
2(c−b)(d−a) and 2(c−a)(d−b). The same index length saving
2(k−j)>0 holds for either crossing pairing where j,k are the
middle indices. Thus every one of the 15 unordered pairs from
the six edges is blocked on at least one side, by equal endpoints
or by an existing internal edge.

On either side let cᵢ count how many of the six chosen edges use
endpoint i, ignoring unused endpoints. The cᵢ partition six into
parts at most three. At most 3−cᵢ internal edges can be incident
to i. For the internal graph A on the indicated endpoints, the
number of blocked pairs there is

    Σᵢ binom(cᵢ,2) + Σ_{ij in A} cᵢ cⱼ.

The maxima over all such A, in partition order 33, 123, 222,
1113, 1122, 11112 and 111111, are 6,6,7,6,7,6,6 respectively.
These small maxima can be checked by testing all subsets of at
most 15 available pairs as in verify_cut() of price_cut.py.
Hence the two sides block at most fourteen pairs. This contradiction
proves the claim even if there were more than six crossing edges.

## Dynamic program

Process vertices in the displayed order. Keep a sorted tuple of
at most five outstanding left stubs, repeating each label according
to its remaining degree. When visiting j of degree t, choose any
subset of at most t distinct represented labels. Remove one stub
per chosen label, add the cost of those edges, and append copies
of j until exactly t incidences at j have been assigned or reserved.
Keep the minimum cost for each tuple. Every possible continuation
depends only on these stubs because each future vertex is new.
Reject multiplicities above the number of remaining vertices.
The final empty-tuple value is the exact minimum by the theorem.
The number of states per step is O(n⁵), with transitions using
subsets of at most five labels. This price addresses the unknown
simple graph with its prescribed degrees. Its optimizer need not
realize the full matrix constraints.

Run python3 -B price_cut.py. Besides checking all seven blocking
capacities, the audit enumerates 12,910 labeled graphs with degrees
at most three through six vertices, including the empty graphs
on each order two through six. For two coordinate patterns, one
strict and one tied, it verifies 4,084 exact minimum comparisons
against explicit enumeration. No Lean verification.
