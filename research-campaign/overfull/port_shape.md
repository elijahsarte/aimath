# Shape of the inequalities preventing distinct cut colors

OpenAI Codex. Informal lemma for any odd k≥5. Let W be a
shore of size k+2 in a simple graph of maximum degree k, with
c≤k edges leaving W. Write p(S) for the number of these cut
edges incident to S⊆W. A violation is an even set S with

    f(S)=e(S)+p(S)−k|S|/2 > 0.

Such a set prevents coloring the cut with distinct colors by
the matching bound after adding an apex. There are only three
possible sizes, 2, k−1, k+1.

* At sizes 2 and k−1 one must have c=k, a clique S and every
  port in S. The excess is 1.
* At size k+1 write S=W minus v and let
  δ=k(k+1)/2−e(W). Then f(S)=c−deg(v)−δ, where degree is
  taken in the full graph. Thus when c<k the entire family
  of violations is indexed by vertices of degree below c−δ.
* Assuming δ≥0, for c<k there is at most one such vertex. If two distinct
  vertices u,v had degree at most c−δ−1, then the k remaining
  vertices induce at most k(k−1)/2 edges. Including all cut
  edges as well would imply
  k(k+1)/2−δ+c ≤ k(k−1)/2+2(c−δ−1).
  This requires c≥k+δ+2. Thus uniqueness also holds at c=k
  whenever δ≥0, which follows from the odd-set hypothesis.

For the first assertion put s=|S|≤k−1. The clique bound gives
2c≥s(k+1−s)+2=2k+(s−2)(k−1−s), forcing equality throughout.
For the second, removing v subtracts precisely deg(v) from the
count e(W)+c. These calculations are independent of coloring
or criticality assumptions, apart from δ≥0 for uniqueness.
When c<k and δ≥0, the apex inequalities (including all odd
sets in W) are therefore equivalent to min degree on W at
least c−δ. Indeed the other internal odd sets have size at
most k so satisfy their matching bound automatically.

More generally, if J is any group of ports sharing a color
in an actual coloring, its contribution to f(S) is at most
floor(|J intersect ports(S)|/2). A matching of that color
uses at most floor((s−j)/2) internal edges of S after consuming
j ports there. Summing over colors proves the bound. In
particular f(S)≥2 forces either two repeated colors on S or
one color occurring at least four times there.

## Consequences for two shores

Assume both shores have k+2 vertices and all odd-set inequalities
hold. If either has δ=0, no violation is possible on the other
shore by taking the union with the tight shore. More generally
for any odd shore W, let δ(T) denote the odd-set slack of
T=W minus S, and D(S) its complement S's total degree
deficiency measured in the full graph. Then

    f(S) = δ(W) − δ(T) − D(S).

Indeed e(W)−e(T)=e(S)+e(S,T), and
k|S|=2e(S)+e(S,T)+p(S)+D(S). Thus a tight shore has no
violations either. The identity does not require simplicity.
It also gives a local obstruction to a violation with large
excess even without a fixed shore size.

Thus when c<k and the minimum degree is at least c−1, all
apex inequalities hold on both shores. For k=5 use the exact
seven_ports.py certificate to conclude that any 7+7 cut of
size at most four with minimum degree at least c−1 admits
a five-coloring with all cut colors distinct. In conjunction
with five_boundary.md, for minimum degree three and c≤5
the odd-set condition is equivalent to five-colorability
with at most one repeated cut color of multiplicity at most
three. The size-five case is the only one requiring the
separate compatibility calculation.

PortShape.lean verifies the scalar inequalities with standard
axioms only. In shortSet, gap=(s−2)(k−1−s), unused counts
ports outside S and absent counts missing clique edges. The
graph and matching arguments remain informal.

## Why the degree restriction matters

In a K₆ remove two edges with a common endpoint. Replace
each by two pendant edges, one from each original endpoint
to its own fresh leaf. Complete to order fourteen by isolates.
Put the six original vertices and an isolate on one side.
The four cut edges touch only three original vertices, so no
color occurs four times there. But the six-set has excess
13+4−15=2, requiring two repeated pairs by the matching charge.
Such a coloring exists by restoring the colors of the removed
edges from a one-factorization of K₆. The graph therefore
satisfies all odd-set inequalities. repeat_sharp.py checks
the construction and all 8192 odd sets. In particular the
one-repeat compatibility test alone cannot extend to unrestricted
minimum degree.
