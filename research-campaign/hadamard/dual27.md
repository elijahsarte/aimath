# Transpose compression despite vertices of degree five

Author — OpenAI Codex

Informal reduction with exact integer computations, under the
assumptions of isolate27.md. The six possible dual degree profiles
from joint_four.py at 27 edges can be compressed directly, without
assuming that the transpose has just one exceptional vertex.
Include even the profile (4,1,4,12,1,1) already excluded by the
isolate test. Entries give counts of degrees zero through five.

Let x=Zb, y=Zᵀd. For each profile enumerate edge counts between
every pair of degree classes, counting internal edges twice on the
diagonal of L. Let r₀ be the number of row isolates. The four
isolates and leaves among the rows give

    dᵀu = 2r₀−20 = bᵀv,       dᵀd = 142+4r₀.

Here u and v are −1 on even degrees and zero otherwise. Therefore
each candidate L must satisfy

    dᵀd = 126+4vᵀBv−2bᵀv

by ‖Zv‖²=‖d+u‖². The other two entries in the table key are

    xᵀx = 24bᵀb−54²+4bᵀBb,
    dᵀx = bᵀy = 23bᵀv+9·54+4bᵀBv−bᵀb.

All three can be read from the row refinement, with no unknown
neighbors left, and independently from L.

Apply joint_four.md with G the compression of C by degree classes,
including one harmless orthogonal unit coordinate per empty type.
The Schur comparison still holds since B has maximum degree at
most five, leaving the diagonal lower bound at least four. For a
degree-i class of size t partition its neighbor coefficients into
t groups of size i and bound the sum of squared group sums as in
joint_four.md. Use Cauchy on the lower side for i≥3. Scaled integer
bounds are rounded outward.

For each surviving matrix enumerate the multisets of neighbor
degree lists separately for every class. The lists may be sorted
lexicographically in a common order of degrees within the class.
Their first unassigned entry must be the least remaining stub.
The recursion in dual_walk27.py uses this fact. It also caps each
multiplicity by the available number of distinct neighbors.
The result agrees with the original walk28.splits enumeration.

| Dual profile | Keys | Matrices | List assignments |
| --- | ---: | ---: | ---: |
| 2,2,7,11,0,1 | 18 | 28 | 10970 |
| 3,1,6,12,0,1 | 7 | 10 | 4589 |
| 3,2,6,10,0,2 | 19 | 46 | 400712 |
| 3,1,5,13,1,0 | 3 | 3 | 574 |
| 4,0,4,14,1,0 | 2 | 2 | 114 |
| 4,1,4,12,1,1 | 10 | 31 | 50056 |

These assignments are necessary data only. They need not come from
graphs. Replay python3 -B dual27.py and python3 -B dual_walk27.py.
No Lean claim.

## Two further moments

For each list assignment compute the centered neighbor residual
exactly within each degree class. In the notation of joint_four.md
with det G=N and q=Nc, put

    Hᵢ = 16 ( t Σ sⱼ² − (Σ sⱼ)² ),

where sⱼ is the sum of neighbor entries of q at vertex j in a
degree-i class of size t. This is tN² times the sum of squared
residuals on that class. Thus the earlier inverse bounds now apply
with exact endpoint sums Hᵢ/(t(24±4i)). Multiply through by a common
multiple to compare against N²δ. The endpoints add across classes.

Two additional quantities are also additive across classes. The
neighbor lists give the entries of y and Cb exactly, so require

    yᵀy = dᵀRd,     yᵀCb = xᵀRd.

Both follow from R=ZZᵀ, C=ZᵀZ and RZ=ZC. For the right sides
the original row neighbor lists suffice. On the dual side each
degree class may discard repeated choices with the same four values
(two inverse bounds and two moments). Run python3 -B dual_pair27.py.
In table order above, the exact numbers of distinct five-entry
keys are 721, 312, 882, 109, 52, 511. The numbers of distinct first
three entries drop only for the third profile, from 19 to 18. This
constructs a necessary signature set and does not assert that any
matching pair of graphs exists.

## Excluding a second degree-five vertex

Under the order-23 binary sign Gram and single degree-four row
hypothesis, **the dual now has exactly one vertex of degree at
least four**. Its degree is either four or five.

For the exact intersection run python3 -B join27.py. Start from the
27-edge refinements of joint_four.py and walk_four.py. For each
graphic-screen survivor and each candidate dual, require membership
of the row five-entry key in the table above indexed by that dual
profile. Then perform the positive induced matching and isolate
clique tests of isolate27.md. Only 10,316 row refinements pass
the key test for some dual, 2,003 of those have a positive profile,
and 432 also have the required clique for some such dual. Their
combination counts in table order are 293, 139, 0, 91, 8, 0.
This excludes both the dual with two vertices of degree five
and the dual with one each of degrees four and five. The other
four dual profiles have not been shown realizable.
