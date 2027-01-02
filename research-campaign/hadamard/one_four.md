# One exceptional degree at order 23

Author — OpenAI Codex

**Informal result with exact Python checks.** For an order-23 sign
matrix whose off-diagonal row products are −1 or 3, suppose the graph
A of 3s has exactly one degree-four vertex and all other degrees below
four. Then m, its number of edges, belongs to

    25, 27, 28, 29, 32, 33, 34, 35.

No column product assumption is needed. Use the notation and identities
in degree_three.md, including R=ZZᵀ, r=Z1, u,v and d,b.

## Conditioning a star

degree_four.py uses the same matrix M as the subcubic test and the
appropriate weight 30 for the degree-four vertex. Its determinant
check D>0 holds for every profile considered. In the Schur bound the
diagonal lower estimate becomes 8. Thus E≤4M, by the same argument
with degree bound four, and the two stub lower estimates must be
at most 5s. The script one_four.py retains 108 states. Every one
has m>4. Positive degrees and identical values of (d,u) suffice to
enumerate candidate neighbors of the unique center, indexed by 22.

For a proposed star let d′ count residual degrees, and let V have four
columns eᵢ+e₂₂−d/m indexed by its leaves. The residual incidence
variance matrix E′ uses d′ and m−4 in place of d and m. Subtracting
the two centered sums of squares gives

    M′ = R−E′ = M + 4V(I+J/(m−4))Vᵀ.

The Schur complement at the constant direction of M′ dominates the
restriction of diag(24−4d) to the perpendicular space, by M′≥M.
This diagonal is at least 4d′ pointwise, including at the center.
Since E′ kills constants and is at most diag(8d′), E′≤2M′. Write
q′=(M′)⁻¹r and s′=rᵀq′−23. As in degree_three.md we must have

    0 ≤ s′ ≤ q′ᵀE′q′ ≤ 3s′.

The code eliminates the four-by-four block VᵀM⁻¹V+(I−J/m)/4
by rational pivots to obtain q′ and s′. Of 241 cases with s′≥0,
92 pass both residual stub tests. All have h=m, forcing binary B.
For each v multiset use its known sum and square sum, and the
attainable range of the dot product of v with each row of Z, sorted
by the number 11+2uᵢ of positive signs. Requiring Zv=d+u leaves 36
cases over 16 profiles.

## Excluding the small cases

For m≤24 only two profiles remain, indexed by degrees zero to four.

    m     profile            possible e
    17    10,0,6,6,1         1
    19    7,0,11,4,1         7,8,9,10

Here u,v are zero-one vectors, u vanishing exactly at the degree-three
vertices, and e is the edge count among vertices with u=1.
residual_four.py obtains the listed e by grouping positive residual
degrees by (d′,q′,u) and enumerating all counts of edges within and
between the groups, respecting the degree sums and simple edge caps.
These counts suffice for the displayed two-sided variance test.

Use ‖b+v‖²=uᵀRu and bᵀv=dᵀu. At m=17 this gives ‖b‖²=78. The six
sites with v=0 have odd degrees totaling 18, and the others have even
degrees totaling 16, requiring at least 54+32=86. This is impossible.

At m=19 put T={u=0}, T′={v=0}, each of size four. Sums on T′ equal
3u−1−d, so the T by T′ rectangle is all −1. Sums on T equal
3v−1−b. Thus T′ degrees are 3. The 19 other degrees are even with
sum 26. The required ‖b‖²=24+8e is at least 88. This leaves e=8,9,10.
A degree six or higher would add at least 24 beyond that minimum,
so the multiplicities of 4,2,0 are e−8, 29−2e, e−2. Also
vᵀBv/2=9 from ‖Zv‖². Thus ℓ=B1_T′ sums to 4 inside T′ and 8
outside.

Write x for the center row as a column vector, I for the seven
isolates, S=Zᵀ1_I. Expanding Zᵀd as in degree_three.md yields

    S = 8−6v−2b+2ℓ+x,    BS = 7(1−v).

Also x sums to 3 and sums to −2 on T′. The identities for Zv and
Zᵀu give bᵀx=4a for a the number of center neighbors with u=1.
Direct row products and the last display imply

    ‖S‖²=119,    xᵀS=−7,    bᵀS=28,    ℓᵀS=28.

isolate_four.py enumerates the multisets by (v,b), taking all
a=0,…,4 and all three e, including the equality case e=8. It
requires each nonisolated column to have some distinct possible
neighbors with the specified ℓ and sum of S. No case survives.

Replay from this folder with python3 -B residual_four.py and
python3 -B isolate_four.py. The scripts use integers and fractions.
These arguments have no new Lean certification.
