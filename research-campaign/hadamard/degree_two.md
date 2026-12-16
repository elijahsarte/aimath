# A binary order-23 sign Gram with maximum 3-degree two is empty

**Informal theorem with finite Python checks.** Let Z be a 23 by 23
sign matrix whose row products off the diagonal are −1 or 3. If each
row has product 3 with at most two others, all off-diagonal products
are −1. In particular a binary Gram at the record or above needs a
row of 3-degree at least three, since the empty graph gives absolute
determinant 24¹¹. The theorem requires no dual product assumption.

## Degree and sum exclusion

Use the notation of dual_cut.md with n=23, row Gram R and column
Gram C. Normalization leaves R unchanged since row sums were already
congruent. Write d for the degrees in the binary graph A, m the
edge count, h the total edge weight in the dual graph B. Then

    m = Σ_{i<j} (2Bᵢⱼ²−Bᵢⱼ),    h≤m,    h≡m modulo four.

For r=Z1=4u−1 we have h=Σ(2uᵢ²−uᵢ), and uᵢ≡dᵢ+m modulo two.
Let U=Σuᵢ, P=Σdᵢuᵢ. On the unit constant vector e and its
orthogonal complement write R in blocks (a,bᵀ;b,D). Then

    a = 1+8m/n,    b = 4(d−2m/n)/√n,   D ≥ 16 I.

The last bound uses maximum degree two. Replace D by 16I, giving
a positive definite lower bound since 16a>‖b‖² by the variance
bound for numbers in [0,2] (equality at a=1 is impossible). Thus
R is invertible and inversion reverses the matrix inequality.
Write t=4U−n, w=n(n+8h)−t², H=n²(16a−‖b‖²),
M=4((4P−2m)n−2mt)=n√n bᵀr. We have eᵀr=t/√n and the squared
perpendicular norm is w/n. Schur inversion of the lower bound gives

    n = rᵀR⁻¹r ≤ w/(16n) + (16nt−M)²/(16nH).

For 1≤m≤22 enumerate degree counts (23−m−k,2k,m−k) of
degrees zero through two. For each site choose all permitted uᵢ
from −5 to 6. Keep only the triples (h,U,P) of accumulated sums,
discarding h>m since all costs are nonnegative. After imposing
h≡m modulo four, degree_two.py finds 340 states over 154 profiles.
None satisfies the displayed necessary inequality.

## Cycle case

If m=23, every degree equals two. Now a=9 and b=0. Since
‖r‖²=n+8h≤9n and D≥16I, equality in rᵀR⁻¹r=n requires h=n and
r constant, necessarily 3 by normalization. Thus B is binary and
Zᵀ1=3·1 by R1=9·1 and invertibility. It follows that B too is
2-regular. From RZ=ZC obtain AZ=ZB. Therefore A and B have
identical cycle lengths. Indeed for each d≥3 the multiplicity
of 2cos(2π/d) counts twice the cycles of length divisible by d.
Recover the counts in descending order.

Fix a row cycle of length l. A Fourier mode of order d dividing l
can appear only on column cycles whose lengths are multiples of d,
by the same eigenvalue argument (also valid for d=1,2 with their
single modes). Its energy is the squared norm of the image by Zᵀ
of the unit Fourier vector supported on this cycle. The constant
mode has energy 32−l. For d>1 the total for all orders dividing d
equals 24d−l, from summing 24+8cos over the d-th roots and
subtracting l for the all-ones matrix. Subtract energies of proper
divisors to recover the energy for exact order d.

For any subset of column cycles, sum the energies of all modes
whose allowed cycles lie entirely inside that subset. This cannot
exceed l times the number of columns there, by orthogonal projection
of their sign columns on the row cycle. Script cycle23.py tests
all subsets for every length in each of the 88 partitions, leaving
only (23) and (3,5,15).

For a row cycle of length l and a column cycle of odd length k
dividing l, the corresponding sign block must be circulant or
reverse circulant with repeating rows. Indeed the Fourier expansion
of the intertwining equation permits only terms of the form
f(i+j)+g(i−j) modulo k since equal cosines have equal or opposite
angles. The two functions can be taken real by conjugation. The
two arguments range independently since k is odd. If both functions
vary their sum takes at least three values, impossible.

For (23), a row has ten minus positions. Their cyclic intersections
at distances 1 through 11 must be 5,4,…,4. Rotate an adjacent minus
pair to positions 0,1. No choice of the other eight positions works.

For (3,5,15), take the 15-row cycle. Each row has three block sums
sₖ over k=3,5,15, constant across the rows. Each block column sum
equals 15sₖ/k by periodicity. Thus Σsₖ=3 and
Σ k(15sₖ/k)²=15(32−15) by the row Gram. The only possibilities
are (−1,1,3) and (1,−1,3). Negating a block leaves its correlations
unchanged. Enumerate cyclic autocorrelations at distances 1 through
7 with these absolute sums. The three sets have sizes 1,2,160.
None of their 320 sums yields (3,−1,…,−1), as checked in cycle23.py.
This exhausts the possibilities. No Lean claim is made.
