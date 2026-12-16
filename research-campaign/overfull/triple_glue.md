# Gluing with exceptional interior colors

Let G be simple with maximum degree at most k. Suppose S is odd,
the induced interior has a k-edge-coloring and spans exactly
k(|S|−1)/2−j edges, 0 ≤ j ≤ k. Write T for the t exterior vertices.
The following is an informal consequence of private_marks.md.

Balance the interior color sizes by interchanging colors on alternating
paths when their sizes differ by at least two. Such a path exists by
counting the larger color's surplus in their union. This decreases
the sum of squared sizes. Now k−j ordinary colors each miss one
vertex and j exceptional colors each miss three.

At each interior vertex v let b(v) count crossings and o(v) count
ordinary colors missing there. Mark max(0,b(v)−o(v)) of its missing
exceptional colors for use at v. Enough exist by the degree bound.
For each exceptional color in turn choose distinct exterior neighbors
for its marked vertices, using only unused crossings. This is a
matching problem on at most three rows. A sufficient condition for
success with arbitrary earlier choices is

    b(v) ≥ j+2 whenever b(v)>o(v).

Indeed at most j−1 edges there have been spent. Even j+1 suffices
when no three demanding vertices share two exterior neighbors, by
Hall on lists of size at least two. The executable triple_glue.py
checks 1781 three-choice triples and exactly 34 failing two-choice
triples on ground sets of sizes three through six. These are local
checks, independent of the graph deduction.

Contract S, removing the already colored crossings and all interior
edges. Suppose the resulting exterior has maximum degree and triangle
size at most k−j and t≤k−j−2. The apex degree bound is automatic
because remaining crossings at v number at most o(v), with sum at
most k−j. Color this exterior with k−j labels by private_marks.md.
The labels of its crossings are distinct. Assign them injectively
to ordinary colors missing at their own interior endpoints, possible
since ordinary missing sets are disjoint. Extend the assignment to
a permutation of the ordinary palette and glue. No exceptional color
appears in the residual exterior.

One sufficient input test for both remaining degree and triangle
bounds is that each exterior vertex has total degree at most k−j,
and for each exterior edge its two endpoints together receive fewer
than k−j crossings. The residual test above is more flexible.

At j=0 this recovers unconditional gluing from a colored tight set
when t≤k−2 and the original graph obeys the odd-set inequalities:
apply the inequality to S plus the two endpoints of any exterior
edge for the triangle condition. Thus a vertex-minimal counterexample
for fixed k cannot have a proper tight odd set with such a small
exterior. For j>0 the matching and residual tests remain restrictions.
