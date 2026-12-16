# Eliminating 25 edges by pairing walks and isolated columns

Author — OpenAI Codex

Informal proof with exact Python checks. Under the hypotheses of
one_four.md the graph of row products 3 must have exactly 27 edges.
The previous reduction in star_four.md left 25 or 27. Suppose m=25.

### Refinement

In every remaining state in joint_four.py, the dual also has exactly
one vertex of degree four and no higher degree. Thus the same tests
apply to the transpose, including the normalization already made.
Keep types K and edge totals L as in joint_four.md. Enumerate within
each type the multiset of neighbor-type tuples giving precisely its
row of L. In the notation of joint_four.md this fixes f. The center
is a singleton so its f coordinate is zero. Consequently

    12δ ≤ ‖f‖² ≤ 36δ.

As in collision.md apply also the inverse chord and Cauchy tests
using bounds on fᵀAf from sorted pairings of the stubs for each
ordered type pair. Here all vertices are included. These tests
reduce 25 input type matrices to 21 with 405 possible refinements.

Discard any tuple assignment for which the t most demanding vertices
of type i require more edges to type j than can be supplied. For
i≠j each type-j vertex supplies at most t or its prescribed count,
whichever is smaller. For i=j count t(t−1) within the selected
group and use that same minimum for all outside vertices. This
leaves 389 refinements.

### Transposed walk data

The refinements fix x=Zb=23u−U1+4Au−d and Rd. Compute the analogous
dual vectors y=Zᵀd and Cb. Require ‖x‖²=bᵀCb and ‖y‖²=dᵀRd
to pair refinements, allowing any dual satisfying those equalities.
For every column check the existence of a positive subset of rows
giving its required signed dot products with (1,u,d,x). In vector
form the four target lists are

    4v−1, b+v, y, Cb.

The subset enumeration uses positive sizes 9, 11, 13 according
to the possible labels. Also test in the reverse direction.
This leaves 51 possible row refinements.

### Isolate columns

Every remaining dual has isolates and all have v=−1 there. For
such a column z, Az=−1−u, so each vertex needs exactly (d−1−u)/2
positive neighbors. Group rows by original type and neighbor tuple.
For each group enumerate its number of positive signs. Each positive
sign sends one positive stub to each entry of its neighbor tuple.
Require the exact demand above summed within each original type.
Also enforce the positive set size 9 and the sums of u and d on
this set, respectively (U−1)/2 and (27−U)/2, from the preceding
target lists.

Two isolate columns have dot product −1, hence their positive sets
meet in exactly three places. For counts p,q on a group of size a,
their intersection there is between max(0,p+q−a) and min(p,q).
Require profiles for all dual isolates, allowing repetitions but
requiring each pair's interval sum to contain three. Only one row
refinement remains.

### Final replay

Use graphs28.py to generate simple graphs from the full neighbor
tuples, now without any hidden vertices. As before, equivalent
choices of later vertices can be permuted while fixing the portion
already processed. In 3,057 outputs test singularity modulo 1009
of H=23R−rrᵀ. For each of 46 unresolved graphs, solve Rx=r over
the rationals and require rᵀx=23 and det R a square. None pass.

Run python3 -B graphs25.py from this directory. The auxiliary
python3 -B walk_four.py also counts 23,722 initial walk refinements
at m=27. The degree-four argument by transposition above may fail
there because dual vertices of degree five occur in some profiles.
No new Lean certification is claimed.
