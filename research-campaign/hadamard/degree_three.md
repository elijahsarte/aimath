# Subcubic binary sign Grams in order 23

**Informal theorem with finite exact Python checks.** Suppose a 23 by 23
sign matrix has off-diagonal row products −1 or 3. If the graph of 3s
has maximum degree at most three, that graph is empty. Transposition
gives the same result for columns. No column product assumption is needed.

The cases of maximum degree at most two are in degree_two.md. Retain
its notation and that of dual_cut.md. In particular write R=24I−J+4A
and C=24I−J+4B, d=A1, b=B1, r=Z1=4u−1, Zᵀ1=4v−1. Write m,h for
the edge sums of A,B and U for the common sum of u,v. We have

    Zv=d+u,    Zᵀu=b+v,    AZ=ZB+1vᵀ−u1ᵀ,
    Σ(2uᵢ²−uᵢ)=h≤m=Σ(2vⱼ²−vⱼ),   h≡m mod 4,   uᵢ≡m+dᵢ mod 2.

Here normalization preserves the row Gram because the row minus
counts already have one common parity. The dual may have arbitrary
integral edge weights at first.

## Profile reduction

degree_three.py takes every degree profile containing a 3 with even
degree sum. In the first Schur bound of degree_two.md replace 16I on
the perpendicular space by 12I, valid by the degree bound. The factor
16 from squaring the off-block coefficient 4 stays unchanged. All 1144
profiles have H>0, so R is positive definite and rᵀR⁻¹r=23. The
bound leaves 604 states (profile,h,U,dᵀu) over 270 profiles.

Use the sharper lower matrix

    M = diag(24−4d) + 4ddᵀ/m − J,   E = R−M.

In fact qᵀEq = 4 Σ_{ij edge}(qᵢ+qⱼ−dᵀq/m)² by expansion.
To check the inverse bound use weights wᵢ=240/(24−4dᵢ) and set

    (x,y,z) = (Σw, Σwd, Σwd²+60m),
    (F,K,L) = (Σwr, Σwdr, Σwr²).

Twice applying rank-one inversion gives M positive definite if
D=z(240−x)+y²>0, checked in code, and

    240z rᵀM⁻¹r = Lz−K²+(Fz−yK)²/D.

Use rᵀM⁻¹r≥23. Enumerating degree classes separately by their
cost and sum suffices as rᵢ²=1+8(2uᵢ²−uᵢ). This leaves 38
states, all h=m, so B too is binary by dual_cut.md.

edge_energy.py expands these to 39 multisets of pairs (dᵢ,uᵢ).
Set q=M⁻¹r, s=rᵀq−23, g=qᵀEq. We claim

    s ≤ g ≤ 3s,    12(g−s) ≤ ‖Eq‖² ≤ 36(g−s).

Indeed E kills constants and E≤24I by the degree bound. Pivot
M on the unit constant vector. The pivot is 1+8m/23 since M1=R1.
The Schur complement is the compression to the perpendicular space
of diag(24−4d)+(4/m−16/(23+8m))ddᵀ, hence at least 12I.
This gives E≤2M by completing the square. For W=M⁻¹ᐟ²EM⁻¹ᐟ²
we have (I+W)⁻¹ ≤ I−W/3 by scalar comparison on [0,2]. Evaluating
on M⁻¹ᐟ²r gives g≤3s. Also g−s=(Eq)ᵀR⁻¹(Eq) by expansion.
The Schur complement of R at the same pivot is between 12I
and 36I by comparison with M and by the norm bound for A. Its
inverse gives the quadratic form of R⁻¹ on vectors orthogonal to
constants, in particular Eq. This proves both bounds.

Two lower bounds for g use the multiset of stubs, with dᵢ copies of
qᵢ. Pair smallest with largest successively to minimize the sum of
squared deviations, by rearrangement. Alternatively for each i take
the dᵢ cheapest distinct possible neighbors and divide the total by
two to correct double counting. These tests leave 11 states.

In each, enumerating v from its sum U and square sum (U+m)/2 gives a
unique multiset. Require |dᵢ+uᵢ−rᵢ|≤Σ|vⱼ−1| by Zv=d+u. For
all states still present v is a permutation of u and takes values
in {0,1} or {−1,0}. We have bᵀv=dᵀu from uᵀZv, and

    8 Σ_{jk edge of B} vⱼvₖ = ‖d+u‖² − 24‖v‖² + U².

The sum over edges is nonnegative, and at most −bᵀv/2 in the
nonpositive case. Four states remain. Each has two positive degree
classes with constant q on each. Enumerate their cross-edge count
and the number of cross neighbors per vertex. These determine g
and Eq by the displayed edge formula, since (Eq)ᵢ is four times the
sum of incident deviations. Applying both bounds above leaves

    m    counts for degrees 0,1,2,3    u on present degrees    cross edges
    19            6,0,13,4                   1,1,0             10 or 12
    22            1,11,0,11                  0,1,1             3,5,7,9,11
    27            3,0,6,14                  −1,−1,0            8,10,12

## Isolate images

For I the set of isolates in A put S=Zᵀ1_I. The following identities
are useful even when A and B have different degree counts.

    Zᵀd = Cv−b−v = 23v−U1+4Bv−b,
    ‖S‖²=|I|(24−|I|),    BS=(Σ_{i in I}uᵢ)1−|I|v,
    ‖b+v‖² = uᵀRu.

For 19 edges let T be the four rows with u=0 and T′ the four
columns with v=0. Row sums on T′ equal 3u−1−d, hence the T by T′
block is all −1. Column sums on T equal 3v−1−b, so T′ has degrees
3. The edge sum formula for v gives eight edges outside T′ and
therefore one inside. If e counts edges inside T, we have e≤1
from the cross-edge bound. There are 7+e edges outside T.
Expanding ‖b+v‖²=uᵀRu gives ‖b‖²=80+8e. But the 19 other
degrees are even with sum 26, giving ‖b‖²≥36+52=88. Equality
forces thirteen twos and six zeros.

Write ℓ for each column's number of neighbors in T′. Computing
Zᵀd from the isolate identities and subtracting the known contribution
of T gives S=8−6v−2b+2ℓ. Thus S=2 on isolates, and 4,4,2,2
on T′. On degree-two sites S=−2+2ℓ. The totals Σℓ=10 on
these sites and ‖S‖²=108 force ℓ=0,1,2 with multiplicities
7,2,4. At each of the seven sites with ℓ=0, BS=0 requires both
neighbors to have S=0, as a degree-two neighbor with S=2 already
has both neighbors in T′. Only two sites have S=0 and each has
only one available edge. This is impossible.

For 27 edges put T={u=−1}, T′={v=−1}. Each has size nine.
Now bᵀv=−12, and T′ has no internal edges by the edge sum for v.
Write ℓ for the number of neighbors in T′. Degrees on T′ are even
with sum 12 and those outside odd with sum 42. If e counts edges
in T then 0≤e≤6 and ‖b‖²=150+8e from ‖b+v‖²=uᵀRu.
Column sums on T are −b−v. Using these sums and Zᵀd gives

    S=b−1 on T′,   S=b+2ℓ−6 outside T′.

Each value is odd with absolute value at most three. Thus on T′
degrees are in {0,2,4}, elsewhere in {1,3,5,7,9}. Enumerate these
multisets and ℓ outside T′ with total 12 and 0≤ℓ≤b. Require
‖S‖²=63, ℓᵀS=0, bᵀS=−42, the last two from BS=−3(1+v).
isolate.py leaves two cases. Both have only 0,2 on T′ and
3 outside. Both have a degree-three vertex with ℓ≥2. Its two
neighbors in T′ must each have S=1, so its neighbor sum is at
least −1, contradicting the required −3.

## A cycle cover with pendant leaves

With 22 edges, u and v each vanish once and otherwise equal 1.
The exceptional row has entries 3v−1−b. Thus the exceptional
column has degree zero, and all other column degrees are 1 or 3,
eleven each. The exceptional column similarly has entries 3u−1−d.
At this column the intertwining equation gives A(3u−1−d)=−u.
Hence each leaf has a degree-three neighbor, and each degree-three
vertex has one leaf and two degree-three neighbors. The same holds
in B.

Index the ordinary rows and columns by leaves and their parents.
Let D,F be the two cycle cover adjacency matrices on the parents.
Write the ordinary sign block as (P,Q;W,H) in this order.
Intertwining gives W=Q, H=P+DQ=P+QF, DH=HF, hence DP=PF.
Row sums of P and Q are both one by the full row sums and products
with the exceptional row. The Gram identities give

    PPᵀ+QQᵀ = 24I−2J,     PQᵀ+QHᵀ=4I.

On a pair of cycles of coprime lengths l,k, both P and Q are
constant in the corresponding rectangles by Fourier expansion.
Only the constant adjacency eigenvalue 2 is shared. The quadratic
form of the first Gram identity on a normalized indicator of the
l-cycle would then give 24−2l≥2lk, impossible for coprime l,k≥3.
Every partition of 11 into parts ≥3 contains a prime part
(the composite choices 4,6,8,9,10 cannot sum to 11). A prime
part must divide every part on the other side, hence divides 11.
Thus both covers consist of a single 11-cycle.

Each intertwining sign block is circulant or reverse circulant
as in degree_two.md. P and Q must have the same direction since
H=P+DQ is a sign block, P is nonconstant and DQ is nonconstant
(D is invertible and Q has row sums one). Functions of i+j and
i−j vary independently modulo eleven, so opposite directions
would produce at least three values. Reverse column order if
necessary. For first rows p,q the first row of H is
hᵢ=pᵢ+qᵢ₋₁+qᵢ₊₁. pendant_cycle.py tries all 213444 pairs.
There are 12221 with h sign, 66 also meeting the first Gram
identity, and zero meeting both. This completes the exclusion.

Replay with python3 -B on degree_two.py, cycle23.py, degree_three.py,
edge_energy.py, isolate.py and pendant_cycle.py. No Lean claim.
