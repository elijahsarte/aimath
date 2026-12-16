# Compressing the residual graph of a single degree-four vertex

Author — OpenAI Codex

**Informal proof with rational certificates.** Continue one_four.md.
The edge counts 32,34,35 are impossible as well, leaving
25,27,28,29,33. This applies to any order-23 sign matrix with binary
row products and exactly one degree-four vertex, all others smaller.

## Compression

shape_four.py enumerates the residual edge counts for every pair of
types, including the higher edge counts, and imposes the same
variance test as one_four.md. The case m=32 already fails here.
Include all row types, separating also by original degree. Let P be
the matrix of type indicators, L=PᵀAP, G=PᵀRP, and set

    c=G⁻¹Pᵀr,   δ=23−rᵀPc,   f=RPc−r.

Then Pᵀf=0, δ=fᵀR⁻¹f≥0. The Schur comparison from degree_three.md
gives, writing D for the diagonal matrix of original degrees,

    fᵀ(24I+4D)⁻¹f ≤ δ ≤ fᵀ(24I−4D)⁻¹f.

The lower bound uses A≤D. For the upper bound complete the square
over the constant direction in R. The Schur complement on its
perpendicular dominates the compression of 24I−4D. Use the variational
formula for its inverse at f, enlarging the maximization to all vectors.

For a type of size t, f is four times the centered sum of the neighbor
values of c at each vertex. Edges to the center contribute a constant
on the type. Take the remaining known multiset of stubs and partition
it into t groups of the prescribed residual degree. Sum of squared
group sums is greatest when consecutive sorted stubs stay together,
by rearrangement or majorization. In degree two the minimum pairs
smallest with largest. In degree three use Cauchy as a lower bound.
These give rigorous upper and lower estimates for δ after subtracting
the mean. The code scales c by det G and rounds the bounds outward
after multiplying by 100800. The matrix solves are integer Bareiss
eliminations with divisibility assertions. This leaves 259 type-count
matrices.

## Dual degree and sign tests

For each v, enumerate b in dual_four.py. Require degree sum 2m,
bᵀv=dᵀu, and

    bᵀb = 23uᵀu − U² + 4uᵀAu − 2dᵀu.

Here uᵀAu is read from L since u is a type vector. Enforce degree
parity and the sorted dot-product bounds from Zᵀu=b+v. There are
2911 combined cases including repetitions of degree profiles.

The two sign moment tests in moment_four.py use

    Zb = 23u−U1+4Au−d,    Zᵀd = 23v−U1+4Bv−b.

Enumerate attainable triples of size, sum of u and sum of d on subsets
of the rows, and analogously for columns. For a sign column of sum
4vⱼ−1, the positive set has size 11+2vⱼ. Its other two moments must
give the prescribed bⱼ+vⱼ and the indicated value of (Zᵀd)ⱼ. Bound
(Bv)ⱼ using the smallest and largest possible bⱼ distinct neighbors
of positive degree. Check also the range for vᵀBv using
‖Zv‖²=vᵀCv. On the row side use the known per-type totals of Au,
checking that each type can meet its sum under analogous bounds.
This leaves 426 cases and removes m=34.

Finally joint_four.py requires one simultaneous vector y=Zᵀd from
the admissible column values satisfying

    1ᵀy=rᵀd,  vᵀy=(d+u)ᵀd,
    (b+v)ᵀy=uᵀRd,  yᵀy=dᵀRd.

Again L supplies the graph-dependent terms. Subtract each coordinate's
four contributions from the target tuple and recurse with memoization,
pruning only outside the remaining coordinate intervals. Of the 374
remaining cases, none has m=35. These are necessary tests only.

Replay with python3 -B dual_four.py, moment_four.py and joint_four.py
from this folder. The first script invokes shape_four.py. No Lean claim.
