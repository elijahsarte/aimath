# One degree-five vertex and subcubic remainder

Author — OpenAI Codex

Suppose an order-23 sign matrix has row products −1 and 3 off the
diagonal, with exactly one degree-five vertex in the graph of 3s
and every other degree at most three. Use the normalization
and incidence variance in one_four.md and degree_three.md.
The exact profile and projection tests below force binary
column products. The possible row edge counts left by these
tests are

    17, 21, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35.

Let M be the earlier lower Gram matrix and E the centered incidence
variance. Dropping the centering increases the quadratic form of E.
On a center edge, bound 4(x+y)² by (22/5)x²+44y² with x at the center.
On every other edge bound it by 8x²+8y². The center has total charge
22, which is 11/2 times 24−4·5. Each other vertex has charge at most
44+16=60, below 11/2 times its diagonal lower bound of at least 12.
The constant-direction Schur complement of M dominates the
compression of that diagonal. Since E kills constants, E≤(11/2)M.
The inverse comparison gives qᵀEq≤(13/2)s where q=M⁻¹r and
s=rᵀq−23. Apply the two exact lower estimates using stub pairings
and cheapest distinct neighbors from one_four.md.

Condition next on all five edges at the center. The same rank
update in one_four.md now has size five. All residual degrees
are subcubic and d+d′≤6 pointwise. Therefore the residual
variance is at most twice the new lower matrix, so the same
two residual tests apply. The case with all edges in the center
star can be checked by its exact Gram inverse. The exact replay
python3 -B one_five.py leaves 687 initial degree-label multisets,
361 conditioned stars, and 237 after the dual label test. Every
conditioned star passing the residual test has h=m, forcing a
binary dual by the trace-of-squares identity of degree_three.md.
audit_five.py checks 923 conditioned inverse vectors against
the explicitly constructed residual lower matrix. The earlier
degree-four regression via residual_four.py retains its original
108, 241, 92 and 36 counts.

## Removing 20 edges

Run python3 -B shape_five.py 17 20. The residual edge counts,
Gram compression and dual profiles are the same calculations as
in joint_four.md, with five fixed center edges. At 20 edges one
star has 66 compressed edge patterns, three passing the variance
test and two passing the Gram projection. Each fixes the row
multiplicities (d,u) to

    (1,1): 14,   (3,1): 5,   (2,0): 3,   (5,1): 1.

Both give the same dual degree profile, with 15 degree-one,
three degree-two, three degree-three and two degree-five vertices.
The three degree-two vertices have v=0 and the others have v=1.
The squared norm of d+u is 184. Since Zv=d+u, equality of norms gives

    8 e({v=1}) = 184 − 24·20 + 20² = 104.

This requires 13 internal edges at v=1 and thus seven edges
meeting the three degree-two vertices, whose degrees sum to six.
This eliminates m=20. At m=17, the same program leaves 119
projected dual profiles counting repetitions, after applying
the established subcubic and single degree-four exclusions.
The proof is informal and the computations are exact Python.

## Removing 17 edges by exact graph replay

Use the surviving 17-edge shapes in shape_five.py, retaining every
neighbor-list refinement passing the projection. The proof for
walk_four.py in collision.md applies with Schur spectrum bounded
between 4 and 44 by the maximum degree five. The lower comparison
uses the incidence lower Gram matrix. The upper comparison follows
from the adjacency bound and subtracting the nonnegative pivot term.
Since the residual f is orthogonal to 1 and R1, the inverse chord
test now uses constant 4·44=176 in place of 320. The separate norm
bounds 12δ≤‖f‖²≤36δ are unchanged because f vanishes at the unique
degree-five vertex, and all others have degree at most three.

Replay python3 -B graphs_five.py 17. There are 1111 neighbor-list
refinements, of which 222 pass the graphical necessary test. The
graph generator and determinant test from graphs25.py examine
525 graph outputs. Seventeen require the exact determinant and
inverse test after modular elimination. None pass. Thus 17 edges
are also impossible in the degree-five case.

## Removing 26 edges

The same calculation for python3 -B graphs_five.py 26 takes two
conditioned stars. Their row profile has eight degree-one and
eleven degree-three vertices with label one, two degree-two
vertices with label zero, a degree-two vertex with label two,
and the degree-five vertex with label one. Both stars have
the same candidate dual label multiset, with twenty ones, two
zeros and one two. After pairing the compressed shape and dual
profile data, eight walk refinements remain. Five pass the
graphical test. There are 4520 graph outputs, with 52 rational
fallback checks and zero survivors. Thus 26 edges are impossible.

The dual profile recursion now caches suffixes with their
remaining degree, degree square and signed weighted sums,
keeping the previous label order and the ascending degree order
within each group. No condition is added beyond necessary
suffix bounds and the parity of the degree and its square.
The historical dual_four.py replay reproduced all counts after
this change.

## Removing 21 edges

The replay for 21 edges used the 31 star cases of one_five.py.
It yielded 2244 neighbor-list refinements, 644 graphical
refinements, 331542 graph outputs, and 2332 rational fallbacks.
There were no survivors. Thus after removing 17, 20, 21 and 26,
the edge counts still possible are

    23, 25, 27, 29, 30, 31, 32, 33, 34, 35.
