# Splitting zero-port vertices at equal order and palette size

OpenAI Codex. Informal theorem. Take n odd, n≥7. On a simple
n-vertex shore with n ports, join the ports to an apex x. Assume
maximum degree at most n and the usual odd-set inequalities.
Select r≥1 zero-port vertices B, writing A for the other h=n−r
tips. Suppose that by adding internal shore edges one can arrange

* B is complete and each vertex of B misses at most one vertex of A,
* at most r edges are missing inside A,
* the degree and odd-set bounds still hold.

Then there is an n-edge-coloring with all ports distinct. The
case r=1 is allowed. This is an equal-order analogue of the
detachment step of private_marks.md, with a different parity bound.

## Color the core

Work in the enlarged graph. Let D count missing edges between
A and B and f missing edges in A. Color the subgraph on A and x
with n colors. For r=1 this uses gap_one.md, and for r≥2 use
private_marks.md. Their premises follow by restriction, since any
triangle must satisfy the odd-set bound. A core with just one tip
is a star and needs no theorem. Balance color sizes to differ by
at most one. For two colors differing by at least two, interchange
them on an alternating path with one extra edge of the larger
color, decreasing the sum of squares. The union of two matchings
is a disjoint union of paths and even cycles so such a path exists.

The core has e=binom(h,2)+n−f edges. Since

    2e−n(h+1−r) = r(r+1)−2f ≥ 0,

each color i has at least (h+1−r)/2 edges. This threshold is an
integer by oddness of n, and can be negative. Choose a distinct
free color at each core vertex for every edge required from it
to the merged B. These stubs can be assigned independently by
the degree cap. The apex already sees all n colors.

## Pay for odd residual loads by counting omissions

Let Lᵢ be the number of stubs assigned color i. Write uᵢ for
the number of vertices of the core where i is neither used nor
assigned to a stub. With eᵢ core edges of this color,

    Lᵢ + uᵢ = h+1−2eᵢ ≤ r,      r−Lᵢ ≡ uᵢ mod 2.

Since the total stub count is hr−D, summing gives

    Σ uᵢ = n(h+1)−2e−hr+D = 2f+D−r ≤ r+D.

Thus at most r+D colors lose a slot when rounding down to pairs.
Since Σ(r−Lᵢ)=r²+D, the sum of floor((r−Lᵢ)/2) is at least
binom(r,2). Allocate this many loops within these capacities.

Apply the aggregate splitting flow in private_marks.md, case 2,
with h original groups and D omissions. Each new B vertex misses
at most one original group. The total number of vertices missing
each group is prescribed by its stub count. Relabel to put each
omission at the intended B vertex. All edges inside B are present
after splitting, and there are no apex edges to B. Restrict the
coloring to the original graph.

## A condition stated in terms of the port counts

Let z be the number of zero tips. At each tip with p>1 ports
mark p−1 distinct nonneighbors. This is possible by the degree
bound, and exactly z marks are made. Let W count zeros marked
at least twice, D zeros marked once, and M unordered pairs marked
in both directions. Take B to be the zeros marked at most once.
When z>0 we have r=z−W≥1. Retaining only marked missing edges
would give f=z−M−D. Thus W≤M+D suffices for the numerical
condition. Check also that the enlargement is feasible. Only the
two tests below are needed beyond the marks, as in dense_apex.md.

* When a pair supports all n ports it must be missing.
* No zero tip may meet every missing edge.

If one of these tests fails one may preserve additional original
nonedges subject to the three hypotheses above. This qualification
matters when many marks have the same endpoint. In particular if
all marks are inside the positive support and at least three tips
have ports, every test holds. There is no bound on the largest
port multiplicity. With z=0 use the cyclic coloring directly.

Run python3 -B zero_split.py. It checks 145696 parameter budgets
and 19866 load vectors. ZeroSplit.lean checks the balance, load,
parity and loop inequalities with standard axioms. Neither the
core coloring theorem nor the splitting flow is formalized here.
