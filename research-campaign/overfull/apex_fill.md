# Saturating one vertex while preserving all odd-set inequalities

OpenAI Codex. Informal general lemma motivated by seven_ports.py.
Let G be a finite loopless multigraph of even order, maximum
degree at most k, satisfying 2e(U)≤k(|U|−1) for every odd U.
Any specified vertex x can be filled to degree k by adding only
edges incident to x, allowing parallel edges, preserving all
these conditions.

Suppose x is deficient. Call an odd set tight if equality holds.
Take two tight sets P,Q containing x. Their intersection cannot
be even. Indeed then the differences are odd. Subtracting their
two internal edge counts from e(P)+e(Q) gives at least
k|P∩Q| by tightness and the inequalities on the differences.
But this expression is twice the internal edges of the
intersection plus its edges to the differences, strictly less
than k|P∩Q| because x is deficient. For odd intersection, the
union is odd and

    e(P)+e(Q) ≤ e(P∩Q)+e(P∪Q) ≤ e(P)+e(Q).

Thus the union is tight. Since the singleton is tight, there
is a unique largest tight set U containing x.

The complement W has odd size and is nonempty. If all its
vertices were saturated then its cut would have size

    k|W| − 2e(W) ≥ k.

Yet the same cut has size at most k|U|−1−2e(U)=k−1.
Choose a deficient y in W. No tight odd set contains both
vertices. Every nontight odd set has slack at least two in
the doubled inequality by parity. Hence adding xy works.
Repeat until x is saturated. Repeating at other vertices also
gives a regular multigraph completion. This argument never
guarantees simplicity or a coloring of the completion.

## Consequence for ports

For odd simple shores, add a new vertex x with prescribed
parallel incidences at the shore vertices. The lemma says
that every feasible assignment under the degree and odd-set
inequalities extends to one with k incidences. Thus when
checking whether every such assignment admits distinct colors
one need only test the case of exactly k. The completion
changes no internal shore edge. This explains the absence of
smaller maximal assignments in seven_ports.py.
