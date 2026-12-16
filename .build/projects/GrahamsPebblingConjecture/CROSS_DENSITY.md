# Forcing a removable six-cycle by weighted paths

In the two-clique setting remove the distinguished pair and consider
only the bipartite cross graph. Suppose it has minimum degree d ≥ 4.
If on either side there is a vertex x with

    deg(x)(d−1) > number of vertices on the opposite side,

then the original graph is an odd partner at order, at every root.
In particular it suffices that the smaller active side have fewer
than d(d−1) vertices. There is no regularity assumption.

Indeed count simple paths x,a,b,y of length three with weight

    1 / ((deg(a)−1)(deg(b)−1)).

Their total is deg(x), by summing over y and then b. If there is no
six-cycle, for each fixed y any two paths share a or share b, since
otherwise their union is a six-cycle. Thus all share a single a or
all share a single b. To see this, two pairs with equal a and distinct
b force every other pair to use that a. If no such pair exists then
all b agree whenever there is more than one path.

For a common a there are at most deg(a)−1 choices of b, each
contributing at most 1/((deg(a)−1)(d−1)). For a common b there are
at most deg(b)−1 choices of a since y is excluded, giving the same
total upper bound 1/(d−1). Summing over y contradicts the displayed
strict inequality. Hence there is a six-cycle. Removing it costs at
most three neighbors at any surviving vertex. Apply TWO_CLIQUES.md.

This is an informal sufficient condition. cross_density.py checks
the endpoint estimate at 12096 oriented endpoint pairs, including
empty path sets, on all 378 six-cycle-free labelled four-by-four
graphs of minimum degree at least two. The path estimate uses d ≥ 2.
The stronger d ≥ 4 is used for removal only.
