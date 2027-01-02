# Extending exceptional colors over saturated exterior vertices

In triple_glue.md the exterior degree restriction can be removed
under a simple port cap. Use the balanced interior coloring and
select the exceptional crossing matchings exactly as there (or any
such matchings leaving at most o(v) ordinary crossings at each v).
Let K=k−j, let m(u) count **remaining** crossings at exterior tip u,
and suppose

    t ≤ K−2,   max m(u) ≤ K−3.

Assume the triangle condition for the final K-color exterior,
for instance m(u)+m(v)<K for each exterior edge uv. Then G is
k-edge-colorable. No exterior degree bound below k is required on
the input. This is an informal consequence of private_marks.md.

Process the j exceptional colors one at a time. With l colors still
to process let p=K+l. The uncolored degree at each exterior tip is
at most p, initially by hypothesis on G. Delete the at most three
exterior endpoints of this step's reserved crossing matching from
the available tip graph for this step only. Let S be the tips not
deleted with uncolored degree p, and write s=|S|. Each has at least
p−(t−1)−(l−1)=K−t+2≥4 remaining ordinary ports since it misses
the present crossing matching. The total ordinary port count is ≤K.

Pick a matching of available uncolored tip edges maximizing the
number of S vertices covered. If u in S is uncovered, every available
neighbor must be matched to a member of S. Otherwise add the joining
edge, dropping the neighbor's previous edge if necessary, to improve
coverage. Thus u has at most s−1 available neighbors by injectivity
of the mate map. Even allowing all three deleted tips, we have

    m(u) ≥ p−(l−1)−3−(s−1) = K−s−1.

For s≥2 this contradicts K ≥ m(u)+4(s−1). For s=1 it contradicts
the cap m(u)≤K−3. Therefore this color covers every saturated tip
using the selected tip edges and the reserved crossings, giving
the induction invariant for the next step. Finally contract the
interior, apply private_marks.md and glue the ordinary palette as
in triple_glue.md. Deleting tip edges preserves the triangle test.

The proof isolates the only possible failure of this matching
procedure without the cap: one uncovered saturated tip with at least
K−2 ordinary ports. If it occurs, it has no available neighbor.
sat_cover.py checks the mate argument's necessary degree condition
on all labelled graphs through six vertices with the prescribed set
normalized to an initial segment. It finds 30885 uncoverable cases.
It does not formally verify the graph argument.
