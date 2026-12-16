# Dual cut and sum constraints for one Gram matrix

Let Z be a sign matrix of order 23 at or above the record. Normalize
row signs so each row has an even number of negative entries. Then
normalize column signs in the same way. The number of column flips
is even by parity of the total number of negatives. Thus all row
and column sums are −1 modulo four. Write

    R=ZZᵀ=24I−J+4A,    C=ZᵀZ=24I−J+4B,
    Z1=4u−1,    Zᵀ1=4v−1,   a=A1,   b=B1.

The matrices A,B are weighted simple graphs, with weight (g+1)/4 at
an off-diagonal product g. Negative weights are allowed. In the
lone-seven domain A has one double edge and all other weights 0,1.
Put m=Σ aᵢ/2 and h=Σ bⱼ/2. For any column x of Z write c=Σ xᵢ.
Then

    Q(x)=m−2 cut_A(x)+(1−c²)/8
        =(Σᵢ Cᵢⱼ²−551)/8.

The cut counts total edge weight between opposite signs. Indeed
xᵀRx=552−c²+8Σ_{s<t} A_st x_s x_t, while this is also
the j-th diagonal of C². Consequently Q is a nonnegative integer.
In the domain of products −5,−1,3,7 in the dual this recovers

    Q(x) = (#3) + 3(#−5) + 6(#7)

from the candidate column alone, with no other columns known.

Since R1=1+4a, we have Zv=a+u. Similarly Zᵀu=b+v. Taking the norm
of Zᵀ1 gives Σ(2vⱼ²−vⱼ)=m. Similarly Σ(2uᵢ²−uᵢ)=h. Thus both m,h
are nonnegative, and m≡h≡Σvⱼ≡Σuᵢ modulo two. Reducing the displayed
vector equations mod two gives

    uᵢ ≡ aᵢ+m,    vⱼ ≡ bⱼ+m   (mod 2).

In particular, if R alone is specified, let O count the vertices
i with aᵢ+m odd. Every one costs at least one unit in h, so h≥O.
Also xᵀu=bⱼ+(c+1)/4. This and Q apart from signs use only
small-integer arithmetic.

For a lone seven in R with all other entries binary (−1,3),
Σ Q over all columns is 2m+8 by trace of R². In every weighted
graph B each edge of weight w contributes 2w²−w toward half
this sum, exceeding w by 2w(w−1), a nonnegative multiple of four.
Hence h≤m+4 and h≡m modulo four. In particular O>m+4 precludes
realizability. If O>m, the dual has h=m+4 and all its entries
must be binary. More generally there are at most (m+4−O)/4
nonbinary pairs in C. In the binary case Q recovers b exactly,
so each candidate column x must satisfy the linear equation
xᵀu=Q(x)+(c+1)/4.

These are necessary conditions on an actual sign matrix. Terminal
descendants from cloning need not be realizable and cannot be
rejected just for failing these tests. No Lean claim.

## A third-moment filter when the dual is binary

Suppose B is simple, so h=m+4 in the lone-seven case. Recover
d=bⱼ=Q(x). Define

    F = (24³−3·24²+72(23+8d)−529+184d+8h−16d²−‖Rx‖²)/32.

Then F must be an integer. In the neighborhood of j, let T count
induced edges and L count edges from that neighborhood to the others
excluding j. The identity is

    F = d−2T+L.

Indeed ‖Rx‖²=(C³)ⱼⱼ. In the cube of 4B−J, the terms with exactly
one B give 4(46d+2h), those with two give −16(2Σ_{k∼j} b_k+d²)
and the three-B term gives 128T. Substitute Σ_{k∼j} b_k=d+2T+L.
This provides a small independent test. Some integer T between
zero and d(d−1)/2 must give 0≤F−d+2T≤d(22−d) and

    0 ≤ h−F−3T ≤ (22−d)(21−d)/2.

This last number of edges lies entirely outside the closed
neighborhood of j. All quantities for the feasibility test use one
column, the given row Gram and its putative dual edge count.

## Degree shortfall budget

For a column x let p count forced-odd sites (aᵢ+m odd) where
xᵢ=−1, and put B=h−O. Define

    U(p)=O−2p+min(B,2p)+2 floor(max(0,B−2p)/6).

Then −U(O−p)≤xᵀu≤U(p). Start with u=1 at forced-odd sites and
0 elsewhere. The only cheap increments of xᵀu flip odd entries
at negative xᵢ from 1 to −1, costing two units of B each for
a gain of two. All other positive increments by two cost at
least six. This follows by taking differences of 2u²−u on each
parity class. Omitting detrimental changes only frees budget,
so spending the cheap changes first gives the upper bound.
Apply that bound to −x for the other side.

Put δ=m+4−h in the lone-seven case. Column j must satisfy

    0 ≤ Q(x)−bⱼ ≤ δ,    Q(x)−bⱼ ≡ 0 (mod 4).

Indeed this difference sums the incident 2w(w−1), a subset of
the nonnegative contributions to δ. The differences sum to 2δ
over all columns. Thus any list of necessary column types whose
lower bounds on Q(x)−bⱼ sum to more than 2δ is impossible.
Use bⱼ=xᵀu−vⱼ with the interval above to obtain these lower
bounds. This applies even when the dual is not binary.

## Coordinate and energy tests

Read the j-th column of RZ=ZC to get an identity behind these tests:

    Ax+u−vⱼ1 = Σₖ Bₖⱼ zₖ,

where zₖ are columns of Z. The right side is a signed sum with
total absolute multiplicity at most (Q+bⱼ)/2, since |w|≤w² for
each integral weight. Thus each uᵢ lies in a known interval centered
at vⱼ−(Ax)ᵢ. Intersect with [−5,6] from row length and impose
the known parity. If bⱼ=Q=0 this determines u exactly.

For a specified bⱼ set yᵢ=xᵢuᵢ. Starting at the smallest permitted
yᵢ, sort all increments of 2 by marginal cost in
2yᵢ²−xᵢyᵢ. The marginal costs increase strictly on each coordinate.
Taking enough cheapest increments to get Σyᵢ=bⱼ+vⱼ therefore
computes the exact minimum cost on the permitted lists with that
total. If the total is impossible or this cost exceeds h, reject
the column. This is independent of requiring xᵀR⁻¹x=1 and can
be used without knowing R⁻¹.
