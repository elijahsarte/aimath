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
