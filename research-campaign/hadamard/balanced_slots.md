# Exact completion from ordinary class totals

OpenAI Codex. Informal characterization with small exhaustive checks.
This applies to arbitrary finite simple graph classes, and in
particular to homogeneous sign masks in the Hadamard search.

## Balancing ordinary degrees

Suppose each ordinary vertex belongs to a class of interchangeable
vertices. Require only the sum of degrees on each class, and allow
all simple edges. The given sums are realizable exactly when their
balanced individual degree sequence is graphical. For class size n
and sum qn+r with 0≤r<n this sequence consists of r copies of q+1
and n−r copies of q. The same holds for a bipartite graph with
classes on both sides and a prescribed sum per class.

Indeed if two vertices u,v in a class have degrees differing by
at least two with u larger, some neighbor of u other than v misses
v. Redirect its edge from u to v. This stays simple, preserves
every class total, and strictly decreases the sum of squares of
degrees. The bipartite argument works without change. Conversely,
any realization of the balanced sequence already has the right
totals. The Havel–Hakimi routines of isolated_corner.py test these
individual degree sequences by adjoining five unused exceptional
vertices of degree zero. In particular the prescribed empty
exceptional block cannot restrict the ordinary realization.

## Attaching distinguished vertices

Allow several distinguished vertices whose mutual edges are fixed.
Each ordinary vertex now has a fixed degree, constant within its
class. For each distinguished vertex specify the number of neighbors
it should have in each ordinary class. For a class of size n each
individual demand must lie in [0,n]. Subtract the total demands
from the prescribed degree sum. Nonnegativity and graphicality
of the balanced ordinary residual sequence are necessary by the
preceding argument and sufficient. Assign each distinguished
vertex a consecutive run of its requested number of ordinary
vertices from a cyclic list, continuing where the previous run
ended. No run repeats a vertex. The total loads in the class
differ by at most one, so the residual degrees have the balanced
multiset. Any realization on a class with those degrees can be
permuted within the class to match the residuals.

The same proof applies with a prescribed neighbor count to each
of two signs for every ordinary vertex. The signs of all vertices
and both target counts are constant within each ordinary class.
Split demands by the sign of the distinguished vertex and use
separate cyclic lists. Test graphicality of the two within-sign
ordinary graphs independently and use the bipartite test for
the across-sign ordinary edges. Permutations in a class need
not be coordinated between the three edge sets. The within-sign
and across-sign realizations are edge-disjoint by definition.

This result imposes no additional fixed individual ordinary
adjacencies or neighbor counts by finer classes. Those may destroy
the interchangeability essential to the proof.

## Reproducible checks

Run python3 -B balanced_slots_audit.py. Starting from zero totals,
the independent oracle considers every potential labeled edge once
and takes the union of attainable tuples with their translations
by that edge. It compares the resulting set with the balancing
test over the entire box of possible class totals. Simple graphs
of order two through seven with up to four classes gave 16,452
positive and 44,550 negative comparisons. Bipartite graphs with
one through five vertices per side and at most five classes total
gave 97,181 positives and 2,094,652 negatives.
