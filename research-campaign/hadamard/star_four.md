# Refining the column cone to a small core

OpenAI Codex. Informal theorem with exact Python certificate. Under
the hypotheses of one_four.md, the number of edges belongs to
{25,27}. The remaining alternatives m=29 and m=33 in collision.md
are excluded as follows.

### Preserve the exceptional rows

For each of the 53 cases from joint_four.py, keep the largest type
intact. Call it the bulk. Split all other types into individual
rows (the core). For every pair of types inside the core choose
precisely the prescribed number of edges from all possible distinct
pairs. For a single type take half its diagonal entry of L. Then
every core vertex needs exactly its original degree minus its new
internal degree as stubs to the bulk. Reject a negative count. Keep
the bulk diagonal unchanged. This enumerates every possible refined
P and PᵀAP up to permutations within each old core type. Retaining
one representative for each canonical matrix suffices since all
row labels within those types may be permuted freely.
Here every refined core has either seven or eight vertices. The
bulk has 16 or 15, respectively.

Run the projection from cone_four.md on these finer types. In a
candidate projected column z of degree b and label v, the singleton
coordinates are now the actual signs of Z in the core. If the core
row i has s_i bulk neighbors, the identity

    AZ = ZB + 1vᵀ − u1ᵀ

forces

    c_i = u_i − v + Σ_{j in core} A_{ij} z_j,
    |c_i| ≤ b+s_i.

The bound already suffices together with the projected column
cone to eliminate all 42 cases with 33 edges and 10 of the 11
cases with 29 edges.

### Neighbor tuples

For the remaining input, characterized by a degree-three row with
u_i=−2, repeat the following additional filter until stable. For
every candidate of degree b≤3 enumerate tuples of b possible
neighbors. They must have positive degree and may not use their
own (b,v) type if it occurs just once. Repetitions of candidate
signs and even multiplicities above the available counts are
allowed to weaken the test. The sum of their v labels is forced by

    4(Bv)_j = (Zᵀd)_j − 23v_j + U + b_j.

Their core signatures must also sum at every coordinate i to
within s_i of c_i, since only the bulk terms were omitted. Each
filter preserves every realizable candidate by induction. Testing
only nondecreasing indices suffices because the constraints use
sums. The initial tolerance at each coordinate is b+s_i and drops
by one per neighbor chosen. If no tuple works, remove the signature.

Finally test the original moment cone using just the surviving
signatures. Every negative result is backed by a separating vector
checked on the target and all columns. No approximate LP tests or
solver iteration limits can eliminate a case. In particular even a
single unresolved refinement would invalidate the claimed exclusion.

From this directory run python3 -B star_four.py, which uses
core_four.py, local_four.py and the earlier cone and joint tests.
The exclusion is specific to binary row Grams with one degree-four
vertex and all other degrees smaller. No Lean claim is made.
