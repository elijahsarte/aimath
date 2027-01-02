# Hadamard

## Prior session — informal, unchecked

Candidate for n = 2 mod 4, n >= 10000, 2n-2 not a sum of two squares. Ratio to Ehlich-Wojtas bound below exp(-1/(400n)). Use spectral stability on both Gram matrices, sign rounding, GA=AH rigidity of sparse errors, then arithmetic obstruction. Asymptotic candidate loss (2 log 2 - 1 - o(1))/n.

## Pair projection at order 23, 2026-12-15

The project seeks the largest absolute determinant of real sign matrices in each order, including existence at Hadamard equality when four divides the order. The immediate Order23Target asks for 2779447296000000. The checked-in R31 verification status reports Lean PASS. Earlier results include the explicit lower witness, normalized global upper 884447039 and above-record restrictions including the exclusion of absolute inner products at least 19. The following proof is informal with exact arithmetic checked by `python3 research-campaign/hadamard/pair.py`. No new Lean certification. GitHub publication pending.

**Any order-23 matrix at or above the witness has absolute inner products at most 15 between distinct rows and between distinct columns.** For a pair of independent rows, reverse one if necessary to arrange inner product g congruent to 3 modulo 4. Their half-sum and half-difference are orthogonal sign vectors on complementary supports of odd size m=(23+g)/2 and even size k=23-m. The first has odd inner product with each other sign row, so projecting off the pair removes squared norm at least 1/m from each. Gram-Schmidt gives

    det(A)^2 ≤ 4mk (23-1/m)^21.

The factor 4mk is the original pair's squared area. At g=-17 the normalized integer determinant is at most 629529556, strictly below 662671875. The remaining excluded values -21 and 19 also fall below the record. Dependent rows give zero, and transposition handles columns. The same argument works for every odd order with odd m. This improves the exclusion threshold to 17. The scalar test stalls at g=15 (806254616) and -13 (819987513). Next exploit the rank constraints of the two coordinate supports to sharpen the projected volume. The older asymptotic proposal above remains unchecked.

## Two large pairs

**At or above the order-23 record, at most one unordered pair of rows has absolute inner product at least 13. The same holds separately for columns.** Informal proof, exact scalar checks by `python3 -B research-campaign/hadamard/double_pair.py`. First apply the single-pair result. Orient two distinct pairs so their products are g,h in {-13,15}, g ≤ h. This is possible even when they share one row.

If h=15, the squared volume of the distinguished rows is at most (529−g²)(529−h²) for disjoint pairs by projecting the second pair off the first. For shared pairs divide this upper bound by 23, by first orthogonalizing both other rows against the common row. For each remaining row subtract at least 2/(23+g) in squared norm as before. Both bounds suffice.

If g=h=−13, the two half-sums u,v have squared norms 5. Put c=|u·v|. For each other row w choose signs so its scalar product with ±u±v is at least two by odd parity. Thus projection removes at least 2/(5+c) in squared norm. In the disjoint case orthogonalize the four half-sums and half-differences starting with u,v. The four-row squared volume is at most 360²(1−c²/25), using squared norms 18 of both half-differences and the change-of-basis factor 16. In the shared case orient the common row r consistently. Both u and v agree with r on their supports, so u·v=c. The other two rows have inner product z=3+4c by expansion. The three-row squared volume equals 23³−23(338+z²)+338z. Checking c=0,...,5 gives a combined normalized ceiling of 640542570 across all 16 cases, attained as a bound for shared pairs and c=1. The older single projection would miss both cases for g=h=−13. Next seek analogous restrictions on pairs of magnitude 11. Publication pending.

## Graph of large correlations

At order 23 and determinant at least the record, **at most six unordered row pairs have absolute inner product ≥9, and at most four have absolute inner product ≥11**. Transposition gives the same two bounds on columns. Informal argument and exhaustive exact scalar and graph checks in `python3 -B research-campaign/hadamard/large_graph.py`, pending Lean and publication.

For threshold g put an edge on each qualifying pair. Write r for the number of edges of a spanning forest. Visit vertices in forest order, projecting each child off at least its parent. This bounds the determinant square by 23²³(1−g²/529)^r, giving r≤3 for g=11 and r≤5 for g=9.

Start a forest traversal instead with two rows of absolute inner product h and t common neighbors in one component. The initial rows may be nonadjacent if connected through a neighbor. If each neighbor's two absolute inner products sum to at least 2a, its projection onto that plane removes squared norm ≥2a²/(23+h), by choosing a signed sum. The first rows contribute squared area 529−h². Grow that component, then all remaining components. At threshold 9 the additional r−1−t child factors are each ≤23−81/23. When r≥4 there must be an edge of magnitude 9, giving projection loss ≥1/7 for every isolated vertex after all nonisolated rows, by the odd half-sum argument. There are at least 23−(2+t)−2(r−1−t) isolated vertices. These bounds are combined in `book`.

* At threshold 11 no diamond (two triangles on a shared edge) occurs. Use the two endpoints, t=2, a=11, r=3.
* At threshold 9 and r=5 neither triangles nor four-cycles occur. A triangle cannot have all magnitudes 9. Normalize all three rows to even negative parity by sign changes, making their products −9, contradicting nonnegative squared norm of their sum. Start with the triangle edge of magnitude ≥11, t=1 and a=9. For a four-cycle start with any diagonal, t=2 and a=9.
* At threshold 9 and r=4 no diamond occurs. Use its shared edge, t=2, a=9 if h≥11. When h=9 every common neighbor has at least one incident edge of magnitude ≥11 by the triangle argument, so use a=10. The closest exclusion is h=11, normalized ceiling 662076950.

The script tests the 20 scalar bounds and enumerates graphs on up to six vertices. For a connected component of rank s there are s+1 vertices. An upper bound from all graphs on that many vertices avoiding the forbidden subgraphs extends to disconnected graphs by maximizing over sums for smaller ranks. For threshold 9 and r≤3 the trivial complete-graph bound gives at most six edges. A remaining obstacle is the six-edge case, including a potential six-cycle. Next test a sharp cycle volume bound using the minimum projection forced by each earlier path.

## Six-edge exclusion, 2026-12-15

Reviewed `Hadamard/Core.lean` and the upstream checkpoint 510202c. The sibling checkout's eb0b3b1 has the same informal lead above. Rechecked the pair, double-pair and large-graph scripts and repaired the previously unfinished six-edge topology check. The missing case was a triangle and a square sharing one edge.

**At or above the record, at most five unordered row pairs have absolute product ≥9. The same holds separately for columns.** This is an informal proof with exact finite checks in `python3 -B research-campaign/hadamard/six_edges.py`. Publication pending. Use the preceding six-edge ceiling, and suppose equality.

* Forest rank three requires a four-clique. After even-parity normalization the script tests all 4⁶ possible internal products. It skips nonpositive squared lengths of row sums. Each outside row either has a product of magnitude ≥3 with one of the four, or all four products equal −1 by congruence modulo four. Its projection loss is at least the minimum of 9/23 and 16 divided by the squared four-row sum.
* At rank four the only disconnected possibility without a diamond is two triangles, counting component ranks. For a connected graph the exact check of 210 six-edge masks on five vertices leaves K₂,₃, two triangles meeting at a vertex, or the triangle plus square. Use the book bound for K₂,₃. For the two triangles multiply their squared volumes, dividing by 23 if they share a vertex by orthogonalizing that vertex first. The triangle plus square starts with the triangle, adds one forest child, then the last child with two earlier neighbors whose absolute product is ≤7 since its diagonal is missing. This last projection loses at least 162/30.
* At rank five take a cycle, necessarily of length at least five, and close it with a child having two earlier neighbors whose diagonal is absent. Complete the forest. There are four ordinary child factors and one closing factor, with at least sixteen isolated vertices.

In the last two ranks charge each isolated vertex the 1/7 loss as before. The largest normalized ceiling across all cases is 656791009 for K₂,₃, strictly below 662671875. No Lean proof added. The next obstruction is five-edge forests and unicyclic configurations.

## Shifted Gram bound, 2026-12-15

**All absolute products between different rows of an order-23 record candidate are ≤11. At most one unordered pair attains 11. At most three unordered pairs reach 9.** Each conclusion holds separately for columns. This supersedes the six-edge estimate. Informal proof with exact rational certificates from `python3 -B research-campaign/hadamard/shifted_gram.py`. No new Lean certification. GitHub publication pending.

Normalize signs of the rows to have even negative parity. Every off-diagonal product is then −1+4X for an integer X between −3 and 4 by the single-pair bound. Separate a distinguished set of rows and let H be the Gram matrix of the remaining m rows. It is positive definite. Let S be the sum of X over the unordered pairs of these m rows. Write J for the matrix of ones, and R = 24m−m²+8S for the positive sum of all entries of H.

Set B=2H+J. Its diagonal is 47, and its off-diagonal entries are 8X−1. Thus tr((B−47I)²) ≥ m(m−1)+128|S|−32S by the integer inequality X² ≥ |X|. Let t be the square root of the actual trace divided by m(m−1), taking the division inside the root. Then

    det B ≤ (47+(m−1)t)(47−t)^(m−1).

Indeed 0≤t<47 since all eigenvalues are positive with sum 47m. No eigenvalue exceeds b=47+(m−1)t by Cauchy on the other m−1 centered eigenvalues. For t positive, interpolate log by the quadratic matching its value and derivative at a=47−t and its value at b. It majorizes log on (0,b] since the third derivative is positive and (x−a)²(x−b)≤0 (Hermite remainder, also immediate by three applications of Rolle). Sum the quadratic at the eigenvalues. Their first two moments agree with those of b once and a repeated m−1 times. This proves the inequality, also trivial at t=0. The bound decreases in t. The script rounds the guaranteed lower bound on t down to six decimal places using integer square roots and verifies each rounding inequality.

By the determinant lemma and Cauchy applied to the all-ones vector,

    det H = 2^(−m) det B (1−1ᵀ B⁻¹ 1) ≤ 2^(−m) det B · 2R/(2R+m²).

The script maximizes over every possible integer S. Let c bound the squared volume of the distinguished rows. The whole determinant square is at most c det H, by orthogonal projection. Furthermore λ_max(H)<L whenever c L ((23m−L)/(m−1))^(m−1) is below the record square and L≥23, by ordinary AM-GM and monotonicity. This gives a sharper bound for a distinguished component consisting of one edge with odd half-sum support u. Process H first, then this pair via its half-sum and half-difference. The cross products of the half-sum with all m rows are odd, so projection onto H loses squared norm at least m/L by the inverse Gram formula. The pair's squared area upper bound gains the factor 1−m/(uL). Multiply these discounts for disjoint pair components.

* Test a single 15 or −13. The latter uses u=5, L=57. The worst normalized ceiling is 660510922.
* Two products 11 give either a rank-two forest sharing a vertex, or two pair components with u=17 each.
* Select any four pairs with magnitude at least 9. If acyclic, apply the four forest factors. For 15 or 16 undistinguished rows there are respectively four or two isolated pair components. Each has u=7 if all products are −9. Otherwise charge one factor of magnitude 11 instead. For 17 or 18 undistinguished rows no discounts are needed.
* If cyclic, either there is a triangle plus a fourth edge or a four-cycle. A triangle contains a product 11 by positivity of the squared row sum. Use the triangle and book bounds above. The script checks each case strictly below the record.

This does not yet exclude a single 11. Further progress needs a stronger isolated block bound or better control of the interaction between a distinguished pair and the remaining rows.

## Forced pair via block cloning

**Every row and column pair in an order-23 sign matrix at or above the record has absolute product at most 7.** This is an informal proof with exact rational checks in `python3 -B research-campaign/hadamard/clone.py`. The preceding shifted Gram result is published at 0a7d6a7 on research/five-codex. This advance awaits publication and Lean verification.

Normalize the rows to have evenly many negatives. Maximize determinant over positive definite symmetric matrices of size n ≤ 23 with diagonal 23 and every other entry congruent to −1 modulo four. These entries lie strictly between −23 and 23. The relaxation includes each corresponding principal submatrix of a nonsingular normalized Gram matrix. Column bounds follow by applying the same proof to the transpose.

**Cloning lemma.** Choose a pair where the entry g differs from −1, so |g|≥3. Delete the two indices, leaving H, and let x,y be their columns to H. Write a,b,z for the two squared lengths and cross term in the H⁻¹ metric, with a≤b. The determinant divided by det H is

    (23−a)(23−b)−(g−z)².

Suppose this quotient exceeds 400. Then a<3. Replace y by x and g by 3. The new matrix is positive definite by the Schur criterion, with quotient (23−a)²−(3−a)². It improves strictly unless g=3 and x=y. Indeed for |z|≤a the old squared penalty is at least (3−a)². Equality throughout forces a=b and |z|=a, g=3 and z=a, hence x=y. For |z|=a+u with u>0, Cauchy gives b−a≥2u. The possible saving in squared penalty is at most 2(3−a)u, strictly less than (23−a)(b−a).

**Unconstrained maxima.** For each partition p of n put

    W = Σ s/(20+4s),     M(p) = 20^(n−length(p)) · Π(20+4s) · (1−W).

This is the determinant of 20I plus four times the diagonal blocks of ones, minus the all-ones matrix. The determinant lemma gives the formula and congruence reduction by the positive unshifted matrix gives positive definiteness exactly at W<1. Write M_n for the maximum. The script checks M_n>400 M_(n−2) for 2≤n≤23. Induct on n, starting at size zero and one. Any maximizer has determinant at least M_n, so the lemma applies to every non−1 pair by the inductive bound on det H. Consequently each such pair has value 3 and has identical columns away from the pair. These pairs form disjoint cliques by transitivity. This gives the claimed block formula for the relaxation maxima, yielding normalized order-23 ceiling 711034613. The argument recovers a classical block form, without a claim of literature priority.

**Preserving one designated pair.** Fix its entry g of magnitude at least 9. Suppose the constrained maximum at size 23 reaches the squared record. Deleting any other two indices leaves a matrix with determinant at most (529−g²)M₁₉≤448 M₁₉ by the Schur complement bound. The script checks that 400·448 M₁₉ is strictly below the squared record. The lemma can therefore clone any non−1 pair among the remaining 21 indices without changing g. Those 21 indices form a block matrix H as above, with each designated column constant on each block.

Pass to the half-sum and half-difference of the designated pair, of squared lengths k=(23+g)/2 and l=(23−g)/2. In block s let A_s,B_s be their cross entries to H. They have the form (x+y)/2,(x−y)/2 with x,y admissible off-diagonal entries. Write w_s=s/(20+4s). By the rank-one inverse formula, the fractional projection loss for the first vector is

    (Σ w_s A_s² + (Σ w_s A_s)²/(1−W))/k,

and similarly for the second. Let v be the sum of the two losses. A_s is odd, so v≥W/k. For c=2/max(k,l) the script checks A_s²/k+B_s²/l ≥ 1/k+c(A_s+1) on every allowed pair of entries. Summing and completing the square in Σ w_s A_s gives

    v ≥ W(1/k+c) − c² k(1−W)/4.

Dropping the projected cross term and applying AM-GM to the two remaining length fractions bounds the determinant by 4kl det H (1−v/2)². Here v<2 by positive definiteness. The exact enumeration over all partitions of 21 and seven possible g gives worst normalized ceiling 647188051, below 662671875. A single entry 7 still survives this relaxation. The next question is how many 7s can coexist, and whether sign realizability rules out the surviving maximizers.

## Three pairs of magnitude seven

**At most two unordered row pairs have magnitude 7, and similarly for columns.** Informal proof with exact arithmetic in `python3 -B research-campaign/hadamard/seven.py`. This uses the preceding exclusion, no new Lean claim. Under the parity normalization every off-diagonal entry is now in {−5,−1,3,7}.

Choose any three entries equal to 7 above the diagonal. They form a triangle, a star, a path, a wedge plus a disjoint edge, or a matching. Keep their incident indices designated. For the first three types fix the internal Gram matrix A on these indices. For a wedge plus an edge take A just on the wedge, for a matching just on the first pair. The other e pairs have fixed internal product 7. All other entries are allowed to range over the four values. In a star the three entries among leaves can be sorted by relabeling, and reversing a path interchanges its two short diagonals. This gives 1, 20, 40, 4 and 1 matrices A respectively. All are positive definite by the exact check.

Let k be the size of A. At level j keep size 23−2j with these same designated data and seek a determinant ≥record²/400^j. Write m=23−2j−k−2e for the nondesignated size. The coarse bound det A · 480^e M_m excludes every level 2 case. Descend to levels 1 and 0. Whenever the coarse bound is insufficient, a maximizer reaching this threshold has the block form on the m nondesignated indices. Indeed deleting two of them yields determinant below the level j+1 threshold, so the cloning lemma applies. All cross columns on each such block are constant.

For a partition p of m write H for the nondesignated Gram matrix. Project A and the extra pairs off H and drop cross terms between these groups by Fischer's determinant inequality. Let x_s be the column of products from a representative of block s to A, and S=Σ w_s x_s. The trace L of the fractional loss for A (conjugate the projection loss by A^(−1/2)) satisfies

    L = Σ w_s x_sᵀ A⁻¹ x_s + Sᵀ A⁻¹ S/(1−W)
      ≥ W min_x (xᵀ A⁻¹ x − 2c Σ x_i) − (1−W)c² Σ A_ij.

The inequality follows by completing a square with S+(1−W)c A1. Take the largest of the sixteen lower bounds c=10/1000,12/1000,...,40/1000 with x ranging over the four permitted entries independently. AM-GM bounds the remaining determinant by det A · (1−L/k)^k. For the matching use the following pair estimate throughout.

For any designated pair with product 7 use the half-sum and half-difference variables a_s,b_s with lengths squared 15 and 8 as in the forced pair argument. Put U=Σ w_s over blocks where b_s≠0, Y=Σ w_s a_s and v=(4W−1)/15. The script checks a_s²≥1+2(a_s+1)−4[b_s≠0], with extra slack at least 32 if b_s=0 and a_s is neither −1 nor 3. Each nonzero b_s has magnitude at least two. Hence the first fractional projection loss is at least

    v − 4U/15 + (Y+1−W)²/(15(1−W)),

and the second at least U/2. The projected pair determinant is bounded by 480 times the product of the remaining fractions. Since 0≤v<1/5 in the required cases, this product is at most 1−v−2U/15. This suffices for all wedge cases and all but two matching partitions.

The remaining partitions are (3,3,3,4,4) and (2,3,4,4,4), with 0.49≤W≤0.51. Each weight is at least 1/24. Any nonzero U therefore contributes an extra loss of at least 1/180. Otherwise an a_s outside {−1,3} gives at least 32/(15·24) extra, and a 3 with all others in {−1,3} forces Y+1−W≥1−2W+4/24>0. Finally if every cross entry to H is −1, between any two different pairs every projected cross entry has magnitude |x−W/(1−W)|≥19/10. The ratio of the joint determinant of those two projected pairs to their separate determinants is at most 1−(19/230)². To see this, orthogonalize one chosen row in each pair first within its own pair, keeping those chosen rows fixed, then use the squared area of the chosen rows and the squared lengths of both residual rows. The chosen rows have squared lengths at most 23. All cases are below the record. The largest normalized cap among cases requiring projection is 662600935.

Two disjoint 7s remain possible under the relaxation. For example with all cross entries −1 and complement partition (3,4,4,4,4) the relaxed normalized bound exceeds the record. The square and sign realizability conditions remain to be used.

## Rigidity around sevens

**At order 23 and determinant at least the record, in even-negative row normalization, adjacent 7s must close with a 3, and adjacent 7 and −5 must close with a −1. For disjoint 7s, all four cross products agree, either all −1 or all 3.** Again this holds separately for columns. Informal proof with exact arithmetic in `python3 -B research-campaign/hadamard/twins.py`. No new Lean claim. Local checkpoint awaiting publication.

Use the same cloning descent for a fixed designated submatrix A, of size k=3 or 4. Test the six forbidden triangles and the 79 forbidden disjoint configurations (four cross entries in {−5,−1,3}, since three 7s are excluded). Swapping endpoints and interchanging pairs reduce the latter to 19 representatives. The existing tangents suffice except for some disjoint cases with mixed −1 and 3 cross products.

For those cases put B=A−J, verified positive definite, T=adj(B), d=det(B), and use r=17/20 for a single 3 and r=1 otherwise. The projection loss matrix P on the k designated rows equals Σ w_s x_s x_sᵀ + S Sᵀ/(1−W), with S as in the preceding section. Complete the square using S+(1−W)r1 to get

    tr(T(P−J)) ≥ W min_x (x−r1)ᵀ T (x−r1) − (1+r²) 1ᵀ T 1 = L.

The minimum covers the whole four-letter alphabet in every position. By AM-GM on the eigenvalues after conjugating A−P by B^(−1/2), det(A−P) ≤ d (1−L/(kd))^k. The script takes the better of this and the previous tangent estimate. Among cases needing projection, normalized upper bounds are 659698157 for the first triangle family, 661953991 for the second, and 661805452 for the disjoint family. Next examine how an additional row can meet the surviving configurations, retaining the same designated block throughout the descent.

## Exact classification of attachments to two sevens in the relaxation

**At or above the record, after even row normalization, every further row meets a double-seven core only at −1 or 3.** More precisely, order the two endpoints of each disjoint pair by their attachment values, then order the pairs lexicographically. For a wedge put the center first and order its leaves. The only possibilities are

* Disjoint with all cross products 3, each pair receives identical attachments. Both row differences in index space are therefore independent eigenvectors of the full Gram matrix of eigenvalue 16.
* Disjoint with all cross products −1, either all attachments are 3 or the first pair receives (−1,−1).
* Wedge, the center value lies between the two leaf values, inclusively.

This applies separately to columns. All eleven listed patterns occur in the positive definite congruence relaxation above the record square. None of these witnesses is claimed to arise from sign matrices. Proof informal, exact finite arithmetic by `python3 -B research-campaign/hadamard/tuned.py` and `python3 -B research-campaign/hadamard/local_search.py` using `extensions.py`. Lean and publication pending.

Designate the core plus one new index as A. Enumerate all 60 sorted attachments from {−5,−1,3}. Thirty fail the preceding triangle restrictions, nineteen more fail the determinant test and eleven survive. Use the same cloning descent, with entries outside A restricted to {−5,−1,3}, allowed because two 7s already occur and cloning preserves this alphabet. The previous tangents suffice at positive deletion levels. For the final level, if needed, retain the exact residual square with a vector shift r (coordinates in thousandths in SHIFTS or all ones). Using B,T,d,P from the preceding section and q(x)=xᵀTx gives the identity

    tr(T(P−J)) = Σ w_s q(x_s−r) − q(r) − q(1)
                    + q(S+(1−W)r)/(1−W).

Since B is checked positive definite, the last term is nonnegative. Sort all columns x by q(x−r), complete each unassigned block with the minimum cost, and drop the residual until all blocks are assigned. The resulting AM-GM upper bound decreases with the cost. Thus when a branch falls short, all later costs at that depth fall short. Equal block sizes can use lexicographically sorted columns by permutation symmetry. Only 174 leaves require testing the residual. The positive witnesses append one block with the reported column and put −1 in every other cross entry to A. The script verifies positive pivots and the exact determinant of the Schur complement with fraction-free elimination. This exhausts what single attachments can exclude via the relaxation. Next test simultaneous attachments and the integrality of Gram square roots.

GitHub research/five-codex last observed at 181db46. New local work is pending publication after HTTP 403.

## Two sevens prohibit every −5

**If two normalized products 7 occur in a row Gram matrix of order 23 at or above the record, every other off-diagonal entry is −1 or 3.** Transposition again gives the column statement. Informal proof and exact arithmetic in `python3 -B research-campaign/hadamard/two_rows.py`. No Lean certification, publication pending.

Only two further rows could still have product −5, by the preceding attachment result. Designate the core plus such a pair as A. Generate the three core automorphism groups by testing every permutation, and sort the two attachments up to these groups and interchange of the further rows. This gives 14, 7 and 13 representatives for disjoint with cross −1, disjoint with cross 3 and adjacent respectively. In the cloning descent keep every undesignated row's attachment to the core in its surviving list (8, 4 or 6 ordered vectors). Cloning copies this attachment intact and retains the alphabet {−5,−1,3} off the core. Start three deletion levels down, where the coarse determinant bound suffices, and use the same vector-shift AM-GM bound on higher levels, taking the best of a fixed list of shifts at each partition.

Only a single shape requires the residual search, at level zero. It has two disjoint 7s with cross −1 and both new rows attached uniformly by −1. Of 126307 leaves, 708 need the actual Schur determinant. The exact normalized caps from those 708 are at most 649764082. Here the scaled matrix is positive definite only if every leading pivot is positive, so a failed pivot safely rejects a candidate. The other cases are excluded by strict determinant inequalities without computing that determinant. The remaining binary exterior is a natural target for forbidden induced path or square-determinant tests.

## Terminal block census for two sevens

**None of the 379 terminal congruence matrices meeting the record threshold with two sevens has square determinant.** Here a matrix is terminal if each product 3 between exterior rows joins twins (identical products to all remaining indices). Proof informal with exact census in `python3 -B research-campaign/hadamard/terminals.py`. Lean and publication pending.

Use the previous results to require a binary exterior and the eleven surviving attachments. These rules are closed under cloning a product 3 between exterior rows. The script excludes determinants at least record²/400² at deletion level two by the coarse bound. It excludes determinants at least record²/400 at level one by the shifted AM-GM test on terminal blocks, sufficient because a maximizing configuration reaching that threshold could be cloned to strict improvement unless terminal. Thus every nonterminal matrix at level zero meeting the record threshold has a strict cloning improvement at any nontwin exterior 3. Terminal matrices have a clique partition of the exterior, each clique having a common attachment, giving exactly the domain of the block search.

At level zero use the same projected determinant test with scalar shifts 0.4,0.5,…,1 and exact Schur determinants at all surviving leaves. Sort each list of block sizes with attachments and minimize over every core permutation preserving its entries. Isomorphism preserves the core as it is precisely the set incident to a 7, so this identifies only equivalent cases. The census gives 184 matrices with disjoint cross −1, 70 with disjoint cross 3 and 125 with adjacent 7s. Their largest normalized caps are 667249250, 667149662 and 667926191. The square check uses integer square roots. This is not an exclusion of general two-seven matrices because cloning need not preserve a square determinant. Next enumerate predecessors of the terminal list.

## Complete two-seven exclusion

**An order-23 sign matrix with determinant magnitude at least 2779447296000000 has at most one unordered row pair of absolute product 7, and at most one unordered column pair of absolute product 7. All remaining pairs have absolute product ≤5.** This improves the two-pair ceiling. Informal proof with exact Python enumeration, no new Lean certification. Publication pending.

See `reverse.md` for the inverse move, support and symmetry arguments. Run `python3 -B research-campaign/hadamard/reverse.py` after the earlier checks in this lane. Always clone a maximum-improvement nontwin exterior 3 in a two-seven matrix. The previous deletion bound makes this strict until terminal. Enumerate every possible reverse step up to permutations of twins, retaining every tied maximum. Integer arithmetic checks the determinant threshold and square obstruction at each visited matrix. Across the three core types 379 terminal, 496 first-level and 29 second-level representatives occur. None has square determinant. Next tackle a single 7 together with one or more −5s. A single 7 alone has a larger relaxed determinant range, which limits the support bound for naive reverse enumeration.

## A nineteen-row binary principal submatrix

**In either normalized Gram matrix of an order-23 record candidate, all entries of magnitude at least 5 are covered by at most four indices. If a 7 is present, at most three suffice.** Thus deleting the cover leaves at least 19 (respectively 20) indices with every off-diagonal entry −1 or 3. This is independent of the square-determinant argument. Informal proof with exact recurrence in `python3 -B research-campaign/hadamard/cover.py`, no new Lean claim. Publication pending.

For the whole positive definite congruence relaxation with diagonal 23, let U(n,k) bound determinant when the graph of off-diagonal magnitudes ≥5 has vertex cover number at least k. Take U(n,0)=M_n from the block maxima. The only additional parameters needed are n=19,21,23 with 1≤k≤n−18. Select such an edge g, choosing a positive one if present. Delete its endpoints to leave H of determinant d and cover number ≥max(k−2,0). Write x,y for their columns to H and a,b,c for their squared lengths and cross product in the inverse metric, a≤b. Let h=b−a. The original determinant is dQ where Q=(23−a)(23−b)−(g−c)².

If dQ≤380M_(n−2), retain this bound. Otherwise Q>380, so a≤(a+b)/2<4 and |c|<4 by AM-GM. Every eigenvalue of the original matrix is <72 by the checked AM-GM inequality at 72, using the trace 23n. Clone y from x and set g to 3. This gives a positive definite matrix of determinant dP where P=520−40a. Only one row and column are modified, so its cover number is ≥k−1.

For g≤−5 write t=(x+y)ᵀH⁻¹(x+y)=a+b+2c. Each entry of x+y is 2 modulo 4, giving t≥z=4(n−2)/72. Expand the squared penalty using |g−c|≥5+c. Then

    P−Q ≥ 16−4a + 18h + (5−a)t + (t−h)²/4
          ≥ 16−4a + (5−a)z + z²/4.

Indeed the first line increases in t≥0 because 5−a−h/2=5−(a+b)/2>1, and after replacing t by z it increases in h≥0. For g≥7 use t=(x−y)ᵀH⁻¹(x−y) and |g−c|≥7−c instead. This gives

    P−Q ≥ 40−8a + 16h + (7−a)t + (t−h)²/4 ≥ 40−8a.

This dominates the previous lower bound since a<4 and z≤7/6. Substitution of P now bounds dQ by

    (9/10−z/40) U(n,k−1) + (36+8z−z²/4) U(n−2,max(k−2,0)).

Take the maximum with the small case. When a positive edge was selected, use coefficients 4/5 and 64 instead for this step only. The resulting normalized upper bounds at k=5 in general and k=4 with a positive edge are 660789041 and 660535043. The next smaller values of k still survive. Next exploit the cover while keeping the precise adjacencies to it.

## Lone seven and modular column moments

**If a seven occurs, its exterior cannot be terminal at or above the record.** Here terminal requires that every exterior product other than −1 is 3 and joins twins. This follows by the previous cloning argument with the single seven fixed. The six allowed ordered attachments exclude −5 except paired with −1, by the earlier triangle lemma. The script `python3 -B research-campaign/hadamard/lone.py` reuses the terminal census for this core. Of 11,228 terminal classes, 22 have square determinants. The following obstruction excludes all 22. Informal argument with exact Python, no new Lean certification. Publication pending.

For such a Gram matrix G a hypothetical sign factor M would have MᵀG⁻¹M=I. Reverse columns to make their first entries positive. For a single column y, record the vector w of its sums within each exterior clique, keeping the two core vertices as separate singleton classes. For each class of size s the sum ranges over −s,−s+2,…,s. By permutation symmetry of adj G, the contribution of this class to yᵀ(adj G)y is (a−b)s+bwᵢ² if a,b are the common diagonal and off-diagonal values (take b=a for a singleton). Cross terms between two classes are likewise determined by their sums. Enumerate every w satisfying yᵀ(adj G)y=det G. Summing wwᵀ over the 23 columns must give the matrix of corresponding block sums of G. In all 22 cases that target fails to belong even to the linear span of the allowed outer products modulo three. The method also applies to nonterminal square candidates when columns have few possible sums.

## Seven adjacent to −5

If an endpoint of a seven meets a −5, designate the resulting triangle A with third product −1. **No −5 occurs wholly outside A.** Informal proof by the cover argument with exact numbers from `python3 -B research-campaign/hadamard/mixed.py`. No Lean claim, publication pending.

Keep the same six attachments to the seven and allow all three values {−5,−1,3} to the remaining vertex. For this class, start with the coarse det A times M₁₆ bound at size 19. At each of sizes 21 and 23 either the determinant is at most 400 times the previous bound or a maximizing matrix has terminal exterior by cloning. Bound the latter using the shifted trace test with r=(719,719,507)/1000. Call the resulting bounds U₂₁,U₂₃. If an exterior −5 existed, apply the previous cover inequality to this edge with z=84/69 (the trace AM-GM test excludes largest eigenvalue 69). The deleted matrix is bounded by U₂₁, with 380U₂₁ below the record square. Cloning retains the triangle and the allowed attachments, hence its determinant is at most U₂₃. Combining the two bounds gives normalized cap 661607024. Next test reverse cloning within this binary exterior.

## A seven adjacent to a negative five forces every other entry binary, 2026-12-16

Scope is Hadamard/Core.lean, in particular Order23Target = MaximumValue 23
2779447296000000. This is an informal deduction supported by exact Python
checks. It uses the earlier near-record restrictions above. No new Lean
verification. The prior informal n ≡ 2 mod 4 idea from the four-project
checkout is retained at the head of this file. GitHub publication of the
preceding campaign was confirmed at 52db0dd. This advance awaits publication.

Suppose G has a 7 touching a −5 and determinant at least D, the square
of the record. Fix the first three vertices with edge labels 7,−5,−1
as in mixed.py. Our previous result gives −1 or 3 on every exterior pair.
If there were another −5, it would occur in one of the ten allowed
attachments x containing −5. Keep this fourth vertex as well and denote
the resulting 4-by-4 block by A. All remaining attachments belong to
the product of the previous 18 choices with {−1,3}. This larger
relaxation is closed under exterior cloning.

Run python3 -B research-campaign/hadamard/mixed_attachments.py for a
preliminary shifted-trace bound. Three cases fail this first test.
The refined test is python3 -B research-campaign/hadamard/mixed_residual.py.
It excludes all ten cases. For exterior size 15 the unconstrained cap
det(A) M₁₅ times 400² is already below D. At sizes 17 and 19 it therefore
suffices to exclude terminal matrices at thresholds D/400 and D,
respectively, by cloning. For each partition maximize the affine lower
bound on the shifted Schur loss over the grid {0.4,0.5,…,1}⁴. In the
notation of the earlier classification, multiply the loss by
100·den·rest, where den is the common block denominator and rest =
den(1−W). The partial search uses

    rest (Σ valsᵢ q(10xᵢ−r) − den(q(r)+100q(1)))

where r is the shift in tenths and valsᵢ = den·sᵢ/(20+4sᵢ).
Use minimum price for unassigned columns. At the leaf add the
nonnegative term q(rest·r+10Σ valsᵢ xᵢ). All comparisons are integer.
No size-17 partition survives even the grid bound. The size-19 search
reaches 46,971 residual leaves in total. None survives to the exact
volume calculation. This leaves precisely the binary alphabet outside
the two special edges. The mixed case still needs reverse cloning and
a sign-factor obstruction. A lone seven with disjoint −5 edges remains
a separate obstacle, as does the family with no sevens.

## Complete mixed-core exclusion, 2026-12-16

**A seven cannot touch a negative five** in either normalized Gram of
an order-23 sign matrix at least as good as the record. Informal
mathematical deduction with exact Python, pending publication. The
previously uncommitted grouped.py, mixed_reverse.py and shared routines
in lone.py and reverse.py were recovered. Running
python3 -B research-campaign/hadamard/mixed_reverse.py completed the
census. mixed_check.py pins that same run's exact counts for replay.

Use the earlier mixed.py argument for binary exterior and its bound on
the deleted matrix at size 21. In fact the normalized bound for 400
times the 21-row determinant is 629515573, below the record. Keep all
18 allowed attachments to the mixed triangle, so this test does not
depend on the newer fourth-row restriction. The reverse.md argument
applies verbatim to exterior pairs except that a change in a core
attachment can give |zᵢ|=2. The support bound used here is different.
At any partial assignment z₀ of z, zero outside assigned coordinates,
Cauchy gives

    V (z₀ᵀz₀)² = V (z₀ᵀz)² ≤ (z₀ᵀGz₀) f.

This is necessary at each recursion node because the final f satisfies
4(V−20γ)f ≤ 5(V−D)V. A nonzero single chosen coordinate also gives
V ≤ 23f. The cost increment for changing c members of a twin class
has self-term 23c+3c(c−1), with cross term from the already assigned
coordinates. Equal-sized twin classes with identical entries to
every index outside their union can be interchanged because all
within-class off-diagonals are 3 and all between-class entries
are constant. Select one source class up to these swaps. After
fixing u,v, the remaining class swaps preserve both of them, so
the counts of changed entries may be sorted. The maximum-clone and
modular-column arguments are unchanged.

At reverse depths 0,1,2,3 the accepted counts are 1678,5196,1605,26.
Of 8505 visited representatives there are two depth-one squares with
normalized square root 663468750, neither admitting even a single
column, and one terminal square at 664062500 with 30 possible sums.
Its block moment equation fails the mod-three span test. The next
case is a seven disjoint from every negative five.

## Disjoint 7 and −5 force a common negative-one endpoint, 2026-12-16

**For each −5 edge disjoint from the seven, one endpoint has product
−1 to both endpoints of the seven.** Thus the vertices of common
product −1 cover every −5 edge. This informal proof uses the preceding
mixed exclusion and exact computation. The mixed work was committed
at f678146. This development awaits publication.

For fixed edges 7 and −5, express the four cross entries in row-major
order with the seven first. The mixed exclusion restricts each cross
entry to −1 or 3. Independent swaps of either edge leave seven orbits.
Run python3 -B research-campaign/hadamard/disjoint_shift.py to see the
preliminary trace inequalities and
python3 -B research-campaign/hadamard/disjoint_residual.py for the
decisive enumeration. The same four-row descent and residual test as
above apply. The 36 allowed attachment types have first two entries in
{−1,3} and last two in {−5,−1,3}. Cloning on the exterior remains legal
even if there are other −5 edges in that exterior, because cloning sets
the chosen edge to 3 and preserves the alphabet. An exclusion at
terminal level therefore implies an exclusion for all matrices with
the fixed four rows' mutual products.

Only three patterns have any terminal matrices at the threshold.
They are (−1,−1,−1,−1), (−1,−1,−1,3), (−1,3,−1,3), with respectively
5710, 69, 2150 surviving signed attachment lists after ordering equal
blocks. These counts include possible symmetries. Each pattern has a
column consisting entirely of −1. An exact maximum over these relaxed
terminal classes would strengthen the cover recurrence for independent
additional −5 edges. No square criterion is assumed for the terminal
matrices, and signs realizing them have not been inferred.

### Excluding a matching alongside a seven

In an order-23 record candidate with a seven, any two −5 edges
intersect. Thus the −5 graph is a star (possibly empty) or a triangle.
Indeed, given two intersecting edges, any edge missing their common
vertex must join the two leaves, and then every edge lies in that
triangle. This is an informal deduction with exact Python bounds,
pending publication, without new Lean verification.

Run python3 -B research-campaign/hadamard/disjoint_match.py.
Suppose the second −5 edge misses the fixed four vertices above.
Deleting that edge's endpoints gives determinant d ≤ low, using
the four-row trace bound at order 21 with descent to order 19.
Cloning across that edge as in the cover argument keeps all four
fixed vertices and satisfies the attachment alphabet. Its determinant
is at most HIGH = (671000000·2²²)² by replaying the four-row
residual census at this relaxed threshold. The three classes in
the preceding order yield (leaves, exact checks, hits) equal to
(212777,671,0), (414,0,0), (4099,10,0).

Since 400·low is below the record square, Q > 400. The eigenvalue
test at 69 now gives z = 84/69. Substituting P = 520−40a into
the cover penalty gives
    dQ ≤ (9/10−z/40) HIGH + (36+8z−z²/4) low.
The three scaled square roots round up to 662369301, 661646904,
661684944, all below 662671875. This rules out the matching.
The preliminary five-row grid in wedge_shift.py alone excludes
only one of 23 shared-endpoint patterns. The remaining patterns
require stronger bounds or terminal enumeration.

### Triangle excluded, hence a two-vertex cover with a seven

Run python3 -B research-campaign/hadamard/wedge_residual.py.
After the matching exclusion, any triangle of −5s exhausts the
negative edges of magnitude five. No −5 can touch the seven.
Consequently every exterior attachment to the five specified
vertices is binary and all exterior edges are binary. This class
is closed under exterior cloning. The five triangle representatives
from wedge_shift.py include duplicates if one permutes the center
with a leaf, which causes no loss.

The five-row residual formula with the single shift (6,6,0,0,0)
in tenths eliminates all five patterns without reaching any leaf,
even at the lower squared target (659100000·2²²)². The original
grid missing zero did poorly on the all −1 cross pattern. As in
the four-row argument, the initial bound is det(A) M₁₄ · 400²,
then terminal checks on 16 and 18 exterior vertices suffice.

Thus all −5s form a star. Its center and one endpoint of the
unique seven cover all large entries, leaving a binary principal
submatrix of size 21. This is an informal argument with an exact
Python check, pending publication. The next issue is whether a
star can have two or more leaves.

### Optimized shifts for stars

Conditional on a seven and at least two −5 edges, all vertices
of the −5 star have product −1 to BOTH seven endpoints. Moreover,
no three leaves have all mutual products 3. Informal deductions
with exact Python verification in wedge_dual.py, pending publication.

For any two leaves, use the five-row shifted trace bound. The
exterior attachments are binary except for possible −5 to the
center. This exceptional case still obeys the previous four-row
restriction. The exterior itself is binary. Both rules survive
exterior cloning. To choose shifts for a block mass a/b, start
with x=0 and at step t=1,…,100 take r=−ax, z=(b−a)t. Minimize
z q(y) − 2 yᵀ adj(B) r over allowed attachments y, then add y to x.
At step 100 retain the shift r/z computed before that addition.
Expansion shows the minimizer also minimizes q(zy−r). There is no
convergence assumption. Each resulting shift gives an independent
valid bound for every partition via the same completed square.
Sixteen of 18 wedge types are excluded. The two surviving bounds
round up to 670507842 and 665834453. Both have uniform −1 cross
products. Apply this to every pair of leaves.

For three leaves this forces any additional −5 attachment to have
first two coordinates −1. Use the six-row bound starting at 13
exterior rows and descending from 17 via 15. Permuting three
leaves leaves only their number of mutual 3s relevant. The case
of three 3s has upper bound 659654949. The other three estimates
exceed the threshold. Next refine the uniform wedge cases.

### At most one −5 edge alongside a seven

The final two wedge types also fail. Run python3 -B
research-campaign/hadamard/wedge_metric.py. Exact arithmetic
bounds the scaled square roots by 653227643 and 656661025.
Hence a seven can only occur alone or with a single −5.
This is an informal proof with Python certificates, pending
publication. No Lean verification is claimed.

The gain comes from varying the whole metric. Let A be either
surviving five-row core. By the uniformity result, every exterior
attachment is binary or (−1,−1,−5,u,v) with u,v binary. This
constraint survives exterior cloning. Use the previous descent
starting at exterior size 14 with terminal tests at 16 and 18.
For block weights wᵢ=sᵢ/(20+4sᵢ), W=Σ wᵢ, m=Σ wᵢ yᵢ, the terminal
Schur complement is S=A−Σ wᵢ yᵢyᵢᵀ−mmᵀ/(1−W).
For ANY positive definite C put q(v)=vᵀC⁻¹v. Completing the
square with shift e gives

    tr(C⁻¹ S) = tr(C⁻¹ A) + q(e) − Σ wᵢ q(yᵢ−e)
                 − q(m+(1−W)e)/(1−W)
              ≤ tr(C⁻¹ A) + q(e) − W min_y q(y−e).

AM-GM bounds det S by det C times the fifth power of this
upper bound divided by five inside the power. The code takes
C=B/f and e=r/z. Positive pivots give Sylvester's criterion
and fraction-free elimination computes the adjugate with a
checked multiplication identity. The heuristic constructing B
subtracts the empirical second moment and outer product term
from A for several trial masses. No approximation hypothesis
enters the inequality. Next apply adaptive metrics to a single
negative edge alongside a seven.

### Equal seven-endpoint products to each negative endpoint

With a seven and one −5, the two seven endpoints have the same
products to each −5 endpoint. Indeed the only asymmetric survivor
in the four-row census is (−1,−1,−1,3). Now that all remaining
attachments are binary, rerun the exact residual census and the
reverse search in reverse.md for this fixed core. The order-21
deletion bound comes from the level-one test in the census.
The support estimate for two sevens also holds with one replaced
by a −5, since its excess absolute product over 3 decreases.
Use the absolute row sum bound on G+J, allowing negative entries.

Run python3 -B research-campaign/hadamard/disjoint_reverse.py.
All 69 terminal classes have nonsquare determinants and no
qualifying predecessors. The two remaining cross patterns are
(−1,−1,−1,−1) and (−1,3,−1,3), where terminal enumeration alone
is insufficient. Informal proof with exact Python computation,
pending publication.

### Prefix bounds for reverse cloning

A search refinement in partial_support.py independently reproduces
the absence of any qualifying predecessor for all 69 asymmetric
roots. Informal derivation and exact Python check, pending publication.

In reverse.md write w for the restriction of the unknown change z
to ANY subset of its support, extended by zero. If w has k nonzeros,
Cauchy gives f · (wᵀG w) ≥ V k² since wᵀz=k. Thus the support test
applies to every prefix using its exact quadratic form. For a new
twin group with c changes of sign ε, add c(20+3c+2ε(Gw)ᵢ) for any
representative i of that group. This prunes all suffixes at once.

If a new exterior product 3 appears between i and the changed v,
cloning i onto v is allowed. Its result is independent of the
changes since v is overwritten, so it can be computed in the parent
G. Reject the whole choice when this would beat the required
maximum V. The independent replay uses both refinements and still
finds zero candidates prior to testing the maximum clone.

### No terminal binary exterior for a seven and a −5

For the remaining symmetric crosses, run python3 -B
research-campaign/hadamard/disjoint_metric.py. The adaptive metric
can be held fixed for the entire residual search. Use the matrix B
returned by the empirical construction with trial mass 64/100 and
100 steps. Its scale cancels in the AM-GM inequality. With d=det B,
T=adj B and q(v)=vᵀTv, use integer shifts r/z. For den, vals and
rest as in the earlier residual search, set

    U = den · (z² tr(TA)+q(r)) − Σ valsᵢ q(zyᵢ−r)
    L = rest · U − q(rest·r + z Σ valsᵢ yᵢ).

For an exterior determinant h the upper bound is
h max(0,L)⁴ / (d³ (4z² den rest)⁴). Give unassigned blocks their
minimum price and omit the last quadratic term until the leaf.
Sort equal-size blocks and canonicalize on the core automorphisms.

The all −1 pattern reaches 735371 leaves and 3006 terminal
representatives, none square. The other symmetric pattern reaches
770983 leaves and 2097 representatives. Its two square determinants
have roots 2789212160000000 and 2791833600000000, admitting 20
and 0 collapsed column sums respectively. The modular moment test
from lone.py excludes both. Together with the asymmetric case this
forces a nontwin exterior 3 in any realization of this domain.
A full inverse-cloning search remains necessary for nonterminal
matrices. Informal argument and exact Python, pending publication.

### One inverse step excluded for the uniform cross

For the seven and −5 with uniform −1 cross products, all 3006
terminal representatives have nonsquare determinant. Now every
matrix reaching one by a single maximum clone is also excluded.
Run python3 -B research-campaign/hadamard/disjoint_level.py.
The partial support search over those roots gives 16121 inverse
candidates counting repetitions, with zero square determinants.
The maximum-clone tie check is unnecessary for nonsquares. This
shows at least two strict maximum clones would be required.
Informal deduction with exact Python evidence, pending publication.

### A seven with a negative five needs at least two strict clones

The other symmetric pattern (−1,3,−1,3) has 11298 inverse
candidates across 2097 terminal representatives, counting
repetitions. Only one square occurs and it passes the maximum
clone test. Its determinant root 2782081843200000 permits just
two collapsed column sums. The mod-three moment obstruction
eliminates it. Run python3 -B research-campaign/hadamard/symmetric_reverse.py
for the exact enumeration. Together with the uniform case this
forces at least two strict maximum-clone moves for any realization.
Informal proof with exact Python evidence, pending publication.

### Fast adjugates along inverse moves

For a change of row and column v by δ with δᵥ=0, set A=adj G,
V=det G, a=A[:,v], γ=Aᵥᵥ and K=(γA−aaᵀ)/V. By block inversion
K is the adjugate of the principal deletion, padded by a zero
row and column. The modified matrix H has the same deletion.
Consequently b=adj(H)[:,v]=a−Kδ and, writing W=det H,

    adj H = (W K + bbᵀ)/γ.

Only diagonals and entries corresponding to exterior 3s are
needed to discard a candidate beaten by a competing clone.
Run python3 -B research-campaign/hadamard/clone_update.py.
Using partial support and this update, the replay checks every
rejection against fraction-free elimination and compares the
whole adjugate on accepted moves. It recovers the same 904
representatives for two sevens. Exact Python, pending publication.

### Complete exclusion of the nonuniform symmetric cross

For the cross (−1,3,−1,3), the complete inverse-clone search
accepts 2097, 9020, 3252 and 31 representatives at depths zero
through three and none deeper. Only the previously excluded two
terminal squares and one first-step square occur. Every square
was tested by collapsed column moments modulo three.
Run python3 -B research-campaign/hadamard/symmetric_full.py.
This replay uses the original binary predecessor search in
reverse.py with recomputation of every adjugate. It is independent
of the faster update and partial support filters. The prefix
inequality in partial_support.py is the binary specialization of
the earlier grouped search for a seven touching a negative five.

Therefore any seven and −5 must have uniform −1 cross products.
Informal deduction with exact Python, pending publication.

### A seven excludes all negative fives

Both normalized Gram matrices of an order-23 record candidate
obey the following implication separately. If a seven occurs,
every other off-diagonal pair has product −1 or 3.

Indeed the earlier exclusions leave only a single −5 with
uniform −1 cross products. Run python3 -B
research-campaign/hadamard/disjoint_full.py. From the 3006 terminal
representatives computed by disjoint_metric.py the partial support
and updated adjugate search accepts 12930, 4319 and 54 further
representatives at depths one, two and three, then terminates.
None of the 20309 determinants is square. The order-21 deletion
bound is the earlier disjoint_match.py bound for this core. Only
identical labeled matrices are memoized via the strict lower
triangle, with fixed diagonal 23. For each accepted inverse move
the maximum clone is checked explicitly.

This completes all seven-with-−5 cases. The remaining domains
are a single seven with binary exterior and no seven at all.
This is an informal argument with exact Python certificates,
pending publication. It does not settle the maximum determinant.

### Lean checkpoint for the matching reduction

Matching.lean passed the targeted pinned Lean 4.37.0-rc1 check
with warnings fatal. All three axiom prints list only propext,
Classical.choice and Quot.sound. HadamardResearch.coverElimination
and belowRecord formally prove the linear elimination and the final
strict comparison for the three matching cases, assuming the clone
identity, the penalty at z=28/23 and the worst numerical caps.
The integer A is the shorter attachment column evaluated in the
adjugate quadratic form of the deletion. HadamardResearch.commonCenter
proves that a nonempty loopless symmetric graph with neither a
disjoint pair nor a triangle is a star.

These formal statements are conditional. The determinant identities,
bounds and exhaustive enumerations establishing the hypotheses in
this application remain informal arguments with exact Python checks.
Publication pending.

### Strict lower bound on a terminal descendant of a lone seven

Start with a seven in a record candidate. All attachments and
exterior edges are now binary. Repeatedly clone along an exterior
3 with maximum determinant improvement, stopping when no strict
improvement remains. Every such terminal descendant must have
scaled square root strictly greater than 667000000.

Run python3 -B research-campaign/hadamard/lone_threshold.py.
The terminal enumeration and deletion check use the same
enumerate_attachments routine as lone.py with four binary
attachments. Of 11164 terminal classes, 4779 meet the upper
cutoff. The inverse replay below these roots visits 19417,
2588 and 7 further representatives at depths one, two and three.
The support bound with two sevens still applies with one seven.
Apply the updated adjugate formula with two fixed vertices.
All six square representatives fail the mod-three moment test.
For this test the implementation keeps the first two exterior
vertices as extra singletons, a valid refinement of twin groups.

This lower bound concerns the terminal descendant only, since
the original normalized Gram need not be terminal. Larger roots
remain to investigate. Informal argument with exact Python,
pending publication.

### Interval pruning raises the lone-seven threshold to 668000000

Run python3 -B research-campaign/hadamard/lone_bands.py after the
previous threshold certificate. The 834 terminal roots in the next
million give a further 10543, 3772 and 62 inverse representatives
at depths one through three after class swaps. The only squares
are first-step representatives admitting 1 and 21 collapsed column
sums. Both fail the mod-three test.

The new filter in clone_interval.py uses the reverse.md notation.
Put D equal to the record square and R=V(V−D). Every admissible
inverse satisfies 4(V−20γ)f+80e² ≤ 5R, so |4e| < V. The loss
identity therefore implies

    V+4e ≥ sqrt(DV + 16γ f).

In particular e is at least floor((floor(sqrt(DV))−V)/4).
For positive e we have 10eV ≤ (40γ−V)f, with
f ≤ floor(5R/(4(V−20γ))). Precompute upper and lower contributions
to e from each unassigned suffix using the sign of each possible
change. Reject a prefix if its interval misses these bounds. Also
use f ≥ V k²/(wᵀG w) for a nonempty prefix w to strengthen the
lower bound on V+4e. Equivalent equal-size twin classes admit
swaps as in grouped.py, so the first such class can have maximum
changed count. This exact Python check and informal argument
are pending publication. Higher terminal roots remain open.

### Lone seven through 669 million

Publication of the 668 million interval checkpoint was confirmed
at 2c02ac4. A separate replay through 668 million without interval
or class-swap filters accepted counts 5613,40401,12802,151 with nine
square representatives including repetitions, all excluded.

The next band (668,669] million contributes 775 terminals followed
by 16930,10906,695,2 accepted inverse representatives. All seven
square representatives fail the column moment test. These are
exact Python counts from lone_bands.run, recorded in lone_next.py
for reproducible replay. No new Lean statement. This proves the
terminal threshold exceeds 669 million subject to the earlier
informal reverse-coverage argument. Higher bands remain to check.

### Strict threshold above 670 million

The same cumulative run from above 668 through 670 million now
checks 1480+40989+34304+3486+31 representatives. Of the twenty
square records including repetitions, all fail the necessary
column moment test. Thirteen are new in the last band. One is
the terminal scaled root exactly 670000000, admitting no collapsed
column. This strict boundary uses the actual determinant comparison,
including equality at the upper endpoint. The cumulative expected
records are in lone_next.py. Exact Python with the previous informal
coverage argument. No change to the Lean claims.

### Strict terminal threshold above 671 million

The previous threshold is published at a972d6b. Exact Python
lone_bands.run from above 668 through 671 million completed
2091+73201+84844+12950+255 representatives and excluded all
39 square representatives by column moments, including repeats.
The additional 19 cases appear in lone_next.py.

The optional twin projection of twin_bound.md further prunes
partial supports. The replay twin_bound.py on 100 distributed
terminal roots yielded identical ordered lists of all 8591 raw
predecessors before and after the filter. Among 155764 prefixes
reaching it, 4401 and 12287 were rejected by the two new tests.
The 671 million threshold replay itself used the original filters.
The matrix inequalities are informal and no new Lean build was run.

### Dual cuts and matching rigidity

In dual_cut.md one Gram and a putative column recover a weighted
dual degree, a neighborhood triangle range and an interval on
the normalized row sums. A convex integer minimum-energy test
rules out 917 of 3707 two-flip perturbations passing the degree
test in each orientation of the known order-23 witness. Exact
Python dual_cut.py and dual_energy.py check all actual columns.

The informal matching_rigidity.md argument excludes every
nonempty matching as the graph of 3s among binary products
for sign matrices in orders n≡3 modulo four, n≥7, except the
three-edge matching in order seven. The exact scalar script
matching_rigidity.py gives the block inverse upper bound
95435/96228 and verifies the sharp cyclic example. These are
not Lean-certified results.

### Maximum degree two excluded in the binary order-23 case

New informal theorem degree_two.md. If every pair product is −1 or
3 and each row has at most two neighbors with product 3, all products
off the diagonal are −1. Exact degree_two.py rules out all 340
sum states over 154 profiles with 1 through 22 edges. For the
regular case, cycle23.py leaves two of 88 cycle partitions after
Fourier energy tests, both excluded by cyclic sign autocorrelation.
The argument applies equally to columns. No Lean claim. Next target
degree three or small departures from the regular case.

### Subcubic exclusion at order 23

Informal theorem in degree_three.md, with exact Python checks. If every
off-diagonal row product is −1 or 3 and the graph of 3s is nonempty,
some row has at least four such neighbors. The same holds for columns.
No dual product hypothesis. This extends the degree-two result.
Schur comparison by itself left 604 states over 270 of 1144 profiles.
The centered edge variance and inverse residual reduce to three profiles
after dual constraints. Isolate images exclude 19 and 27 edges, and
the 22-edge profile forces a pendant cycle whose 213444 sign-block
candidates all fail. Replayed degree_two.py, cycle23.py, degree_three.py,
edge_energy.py, isolate.py and pendant_cycle.py with python3 -B. No new
Lean certification. General order-23 maximality remains open here.
Next investigate degree four using stronger incidence bounds or a
small number of high-degree vertices. Publication pending coordinator.

### One degree-four vertex — OpenAI Codex

Informal theorem one_four.md with exact Python. A binary order-23 row
Gram with a single degree-four vertex and all other degrees at most
three requires 25,27,28,29,32,33,34 or 35 edges. Conditioning the four
incident edges and testing the residual variance plus dual constraints
leaves 36 cases over 16 profiles. The two cases below 25 edges fail
dual degree squares or isolate images. Replayed residual_four.py and
isolate_four.py, including the previously omitted equality e=8. No Lean
claim. Next investigate the high-density dual profiles. GitHub last
observed at 8efe819, new additions pending coordinator publication.

### Joint dual cuts — OpenAI Codex

The informal projection and dual moment proof in joint_four.md removes
32,34,35 edges from the one-four list. Exact dual_four.py, moment_four.py
and joint_four.py replays reduce 2911 combined cases to 426 and then 374,
leaving only edge counts 25,27,28,29,33. Next impose the full Gram on
the type sums. No Lean promotion. Publication pending coordinator.

### Removing 28 edges — OpenAI Codex

The one-degree-four case now allows only 25, 27, 29 or 33 edges.
See collision.md for the informal proof and graphs28.py for exact
Python replay. Verified 175,455 graphs including 666 rational pivot
checks and zero survivors. No Lean claim. Next check simultaneous
projected type images for the 29 and 33 cases. Last verified remote
five-codex checkpoint 649ad75, publication of this result pending.

### Projected column cone — OpenAI Codex

cone_four.md and exact cut_four.py and cone_four.py replay exclude
14 of 53 joint states with 29 or 33 edges via independently checked
separating vectors. The 10 and 29 other inputs need integer tests.
No Lean certification here.

### Singletons and neighbor tuples — OpenAI Codex

The one-degree-four binary case now requires 25 or 27 edges.
See star_four.md. Exact python3 -B star_four.py rejected all 11
m=29 and all 42 m=33 cases, by conditional projection and cone
certificates. Informal proof, no Lean claim. Next reduce the
25/27-edge cases by using their isolated rows and columns.

### Eliminating 25 edges — OpenAI Codex

The binary one-degree-four case now requires exactly 27 edges.
See pair25.md for the informal proof. Replayed python3 -B graphs25.py
and python3 -B walk_four.py exactly, with 3,057 graphs and 46 exact
fallbacks, no survivors for m=25. No Lean promotion. At m=27 some
duals have degree five, so the transpose argument needs extension.
Next test isolate multiplicity and local positive stub demands directly.
Publication pending coordinator.

### Several isolate columns — OpenAI Codex

The 25-edge exclusion is published on research/five-codex in d2d31ad.
In the remaining one-degree-four m=27 case, the exact simultaneous
isolate screen leaves 6,026 of 23,722 walk refinements and removes
the four-isolate degree-five dual. See isolate27.md and isolate27.py.
Dropping row isolates must leave nullity at least s−1 for s dual
isolates. This is an informal proof. The new symmetric matching
screen in matching27.py passed all 1,582 five-vertex witnesses.
The capacity and matching screens can be applied successively.
No Lean claim or complete exclusion. Publication pending coordinator.

### Local isolate capacities — OpenAI Codex

The initial simultaneous screen was committed in d1cf767. Exact
python3 -B isolate27.py local reduces 6,026 surviving refinements
to 785, leaving dual types (2,5), (3,5), (3,4), (4,4). With isolates
on both sides the reduced adjacency nullities have the same excess
above s−1 and r−1. Informal proof in isolate27.md. No Lean claim.

### Transpose at degree five — OpenAI Codex

1993ff3 records the local isolate capacities. dual27.md now gives a
separate transpose compression that works also at degree five.
Exact dual27.py and dual_walk27.py enumerate six profiles, with walk
counts independently checked against walk28.splits. Next compare
the two axes using xᵀRd=yᵀCb and both squared norms. Informal only.

The degree-five compression first appeared in f8a056a. Exact
dual_pair27.py constructs five-entry dual keys including yᵀCb
using the exact residual variance for each neighbor multiset.
This combines the two axes without imposing degree four on the dual.

### Matching replay — OpenAI Codex

The dual keys are committed in e333c95. python3 -B isolate27.py match
completed on all 23,722 walk refinements and leaves 753, down from
785 after local capacities. The four-isolate degree-four dual part
drops to 15 combinations. Informal and exact Python only.

### Paired mask realization — OpenAI Codex

448cc67 records the full 753-refinement matching screen. The new
pair_masks27.py implements exact simple-graph existence for two
marked isolate sets with specified neighbor types. Independent brute
enumeration agrees on 3,876 small profiles. Informal proof in
pair_masks27.md. The order-23 effect remains to be measured.

### Excluding a second exceptional dual vertex — OpenAI Codex

b8f0e72 records the paired-mask solver. Exact python3 -B join27.py
now reduces 753 candidate refinements to 432 and excludes the
dual profile with two degree-five vertices. In every remaining
dual exactly one degree exceeds three, and it is four or five.
See dual27.md. Informal proof and exact Python only. Next apply
the two-mask existence test to each pair in a profile clique.

### Shared graph realization — OpenAI Codex

The order-23 joint count was published in e63c2d1. all_masks27.py
extends the graph recursion to all isolate sets simultaneously,
without relaxing to pairwise graphs. Exact comparison on 52,360
three-bit profiles and a four-set witness passed. See pair_masks27.md
for the informal reasoning. Not yet applied to all order-23 cases.

### Three remaining dual profiles — OpenAI Codex

3063c2c recorded the multi-mask engine. At order 23 real27.py
reduces 432 refinements to 183 with exact pairwise graph existence,
excluding all four-isolate duals. See pair_masks27.md. The remaining
dual has two or three isolates. Exact Python and informal only.

### Degree-four transpose excluded — OpenAI Codex

reverse27.py --degree-four and audit27.py passed with exact integer
arithmetic. Neither degree-four dual profile admits simultaneous
isolate graphs. Both remaining dual profiles have a unique vertex
of degree five. reverse27.md describes the proof, corrected scaling
and independent norm replay. The marked enumeration passed the
small independent cycle check (24 orbits). No Lean claim.

### Degree-five transpose with three isolates (OpenAI Codex)

The exact reverse27.py run excluded (3,1,6,12,0,1) on the column
side. In 838 compatible refinements none had a common graph for the
required isolate masks. The degree-four counts also reproduced.
Consequently the only remaining transpose degree profile in the
27-edge one-degree-four row case is (2,2,7,11,0,1). See reverse27.md.
The argument combines an informal reduction and exact Python checks.

### One degree-four vertex excluded (OpenAI Codex)

The full python3 -B reverse27.py replay exited successfully.
The final transpose profile (2,2,7,11,0,1) had counts
6611/6611/3442/1651/0 through the norm, graphical, one-mask,
clique and common-graph filters. All four transpose profiles at
27 edges are now excluded. Together with the published reductions
for the other edge counts, this excludes every order-23 sign
matrix whose row products are −1 or 3 and whose graph of 3s has
exactly one degree-four vertex and all other degrees at most
three. The statement also applies to columns by transposition.
See reverse27.md. Exact Python with an informal graph reduction.
Next treat two degree-four vertices and the isolated degree-five case.

### Fourth Gram moment (OpenAI Codex)

The one-degree-four exclusion is published in ba70163. The new
identity in fourth27.md constrains two degree-list refinements by
comparing the fourth moment of the all-ones vector on one axis
with a weighted adjacency quadratic form on the other.
Exact checks passed 32 seeded sign matrices and 98,304 graph and
type instances. Distinct-neighbor bounds improved the upper
interval in 91,297 cases. No new order-23 exclusion by this test.

### One degree five and subcubic remainder (OpenAI Codex)

The fourth Gram moment was published in cc96445. The unique
degree-five row case forces a binary transpose and leaves 237
star configurations. Exact one_five.py and audit_five.py checks
passed, the latter verifying 923 explicit inverse vectors.
The degree-four residual and dual regressions reproduce the
published counts. The low-edge replay shape_five.py excludes
20 edges because the dual zero-label degrees cannot meet the
count forced by the squared norm of Zv. The remaining edge
counts are 17, 21, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35.
At 17 edges 119 projected pairings survive the previous dual
obstructions. See one_five.md. Exact Python with informal proof.

### Eliminating 17 edges from the degree-five case (OpenAI Codex)

The initial degree-five screen was published in ce98af5.
graphs_five.py 17 used the wider exact inverse chord at degree
five, then replayed 525 graph outputs with 17 rational fallbacks
and zero survivors. The remaining possible edge counts are
21, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34 and 35.
See one_five.md. Exact Python, informal reduction.

### Partial conditioning and component formulas (OpenAI Codex)

The residual variance test still works when only two edges per
degree-four vertex and four per degree-five vertex are fixed.
See conditioned_gram.md and conditioned_gram.py, with 2048
exact inverse comparisons. component_gram.py also computes the
Gram determinant and root inverse by independent connected
components, verified on 1024 graphs. Informal formulas and
exact Python. These open a smaller enumeration for two high
degree vertices.

### Eliminating 21 and 26 edges from the degree-five case (OpenAI Codex)

Exact graphs_five.py replays gave 331,542 graph outputs and 2,332
rational fallbacks at 21 edges, and 4,520 outputs and 52 fallbacks
at 26 edges. Neither case had any survivor. The remaining edge
counts are 23, 25, 27, 29, 30, 31, 32, 33, 34 and 35. The cached
dual profile generator keeps the historical dual_four.py counts.
See one_five.md. Exact Python with informal reduction.

### Two degree-four vertices (OpenAI Codex)

two_four.py tests partial stars at two degree-four vertices.
Exact counts are 414 row degree-label multisets, 2991 partial
stars after the residual tests, and 2748 after the dual label
test. The inverse update agreed with 128 direct rational
checks. The dual must be binary except at (m,h)=(33,29)
or (35,31). See two_four.md for the sixteen remaining binary
edge counts. The reduction is informal with exact Python.

The component calculation also gives a modular singularity
screen for the root Gram modification. component_mod.py agreed
with direct pivoted modular elimination on all decisive cases in
4096 graph and prime comparisons. No singular case was rejected.

### Two degree-four vertices at 17 and 18 edges (OpenAI Codex)

The partial-star reduction is published at 8077c63. Exact
two_four_low.py rules out 17 edges by the dual square sum
78<86 after all 116 residual type matrices give one edge
between labels one. At 18 edges the eleven graph outputs
are all rejected by the modular determinant. The two-center
low-edge reduction is informal with exact Python replay.

### Two degree-four vertices at 19 edges (OpenAI Codex)

The 17- and 18-edge exclusions were published in 550cf32.
The 19-edge replay had 12,655 type matrices after the dual
screen and enumerated 14,657 graphs with 85 rational fallbacks.
No graph passed. See two_four.md for the remaining counts.
Exact Python with informal proof.

The optional compiled modular pivot screen matches the default
Python screen on all 33,866 labeled graphs of orders two through
six. It reproduced all graph and fallback counts at 17 and 26
edges in graphs_five.py. See gram_kernel.md. The exact fallback
is shared with the Python replay.

At 21 edges in the two-degree-four case, exact full conditioning
on both stars leaves no candidate passing the residual variance
and dual label tests. Replayed two_four_low.py 21. This narrows
the remaining binary edge counts to 23, 24, 25, 27–35.

The next exact replay, two_four_low.py 23, enumerated 18 full-star
cases, 37 type matrices, 98 walk refinements, 92 graphical
refinements, and 92,260 graph outputs, with zero Gram survivors
and zero rational fallbacks. This excludes 23 edges in the
two-degree-four case under the documented graph reduction. The
unresolved binary counts were 24, 25, 27–35.

### Exact integer-cut helper regression

Before applying integer_four.py to the remaining 29- and 33-edge
profiles, integer_four_selfcheck.py compares its feasibility helper
with exhaustive enumeration on 680 small exact systems. The 435
single-family cases cover sizes 1–3, every nonempty subset of
{0,1}², and all target vectors in {0,…,k}². The 245 two-family
cases use all nonempty subsets of {0,1} and target sums 0–4. All
yes/no decisions agree and no run reaches a limit status. This
validates only the helper on small systems; it does not establish
the remaining Hadamard exclusions.

At 24 edges, `two_four_low.py 24` enumerated 142 full-star cases,
42,189 type matrices, 848,497 walk refinements, 471,966 graphical
refinements, and 27,136,862 graph outputs. Its exact Gram replay
performed 298,269 rational fallback checks and found no survivors.
This excludes 24 edges under the documented informal graph
reduction; the finite computation completed exactly. The remaining
binary counts in the two-degree-four case are 25 and 27–35.

OpenAI Codex. The exact 25-edge replay completed with 1,634 type
matrices after the dual screen, 136,143 graph outputs and 590
rational fallback checks. No graph survived. Under the informal
graph reduction the remaining binary counts are 27–35. The
nonbinary cases require a separate analysis. See `two_four.md`.

`two_four_low.py --star-range START STOP` now replays a bounded
range of conditioned stars and checks how many it processed.
Summing disjoint ranges reproduced the unpartitioned 17- and
18-edge counters exactly. The 27-edge prefilter found 44 full-star
cases in five degree-label profiles. Range [0,2) passed four
type matrices through the dual screen and produced no walk
refinement. Full 27-edge coverage is still pending.

### Exact residual-pairing bounds (OpenAI Codex)

The two-center replay now uses exact remaining stub-energy bounds,
and its optional compiled modular screen retains the rational fallback.
The energy bounds passed 43,164 comparisons to filtering all type
matrices on 942 small profiles. The checked 17-, 18-, 19-, and 25-edge
counters agree with the published results. The streamlined exact
Gram update passed 128 direct rational full-star comparisons.
At 27 edges the first four of 44
conditioned stars yielded ten type matrices passing the dual filter
and no walk refinement. See the shard table in `two_four.md`. The
unfinished binary case still needs [4,44) at 27 edges and the 28–35
cases. This checkpoint adds no Lean certification. Commit `3718be4`
is independently confirmed reachable from `research/five-codex`.

### Nonbinary transpose cases excluded (OpenAI Codex)

At each of (m,h)=(33,29) and (35,31) there are zero surviving
fully conditioned two-center stars. The earlier exact partial-star
reduction listed these as the only nonbinary transpose possibilities.
Hence an order-23 record candidate with a binary row graph, exactly
two degree-four vertices and maximum degree four has a binary column
graph. Reproduce with `python3 -B -X utf8 two_four_nonbinary.py`.
The argument combines an informal reduction and exact Python checks.
The unresolved binary counts remain 27–35. Commit `f56b3f5` is
independently confirmed reachable from `research/five-codex`.

### Trace and compression determinant checks (OpenAI Codex)

The third and fourth Gram traces couple the triangle and four-cycle
counts to degree statistics fixed at the type-matrix stage. Exact
checks also validate upper determinant bounds via Fischer and the
Schur trace fixed by type neighbor lists. `two_four_spectral.py`
passed all 1,098 small graphs and three partitions per graph.
The coarse checks retained all 4,107 compatible dual profiles at
25 edges, and the refined bound retained all 5,409 graphical
refinements. These remain exploratory constraints. Next test
whether transposed full-star degree-label profiles can exclude
additional duals at 27 edges. Commit `eb36b49` is published on
`research/five-codex`.

### Coupled sign margins and isolate rank (OpenAI Codex)

The exact 27-edge prefilter reproduced 44 stars in five profiles.
The first five stars give 3,636 type matrices and 3,766 compatible
dual profiles before the new checks. Reverse full-star membership
rejects 25 of 35 two-center duals and matching block totals rejects
five profiles. The two-label case solves four independent binary
margin problems for the row and column sign equations. See
`two_four_reverse_filter.py` and `two_four.md` for exact tests.

The new Frobenius bound constrains the nullity of the adjacency
matrix after deleting isolates. At order 23 no dimension is lost
when both axes have five isolates. `--isolate-kernel` applies this
necessary condition during the graph generator through mod-two
prefix rank. The exact star-4 replay [4,5) completed all 3,626
type matrices, 1,647,933 walk refinements, 307,931 graphical
refinements, and 8,732,721 generated graphs. The compiled modular
screen followed by 104,428 exact rational checks found no survivor.
Star 5 [5,6) also completed: 557 type matrices, 24,723 walk
refinements, 4,022 graphical refinements, 142,466 generated graphs,
and 1,412 exact rational checks, with no survivor. Star 6 [6,7)
completed 5,734 type matrices, 2,370,555 walks, 622,207 graphical
refinements, 16,944,254 generated graphs, and 125,489 exact rational
checks, with no survivor. Star 7 [7,8) completed 719 type matrices,
17,154 walks, 5,115 graphical refinements, 143,960 generated graphs,
and 5,167 exact rational checks, with no survivor. These are exact
Python computations supporting the informal graph reduction, not
Lean certification. Star 8 prefilter [8,9) now processed 3,403 shapes; all survived
the dual, two-label, aggregate-margin, and positive isolate-kernel
screens. Its graph-level replay remains pending. Other 27-edge stars
and 28–35 remain open. Publication pending.

### Mutual signed-subset filter for 27 edges (OpenAI Codex)

`mutual27.py` completed with exit code 0. It retained 105 paired
refinements across degree profiles `(2,2,7,11,0,1)` and
`(3,1,6,12,0,1)`. The exact per-profile weighted, moment-key,
graphical, isolate-clique, forward/mutual subset, and paired counts
are recorded in `mutual27.md`. These independent signed-subset tests
do not enforce one shared global sign matrix, so all 105 are unresolved
necessary-condition profiles rather than realizations. No Lean claim.

### Per-column lift at 28 edges (OpenAI Codex)

The bounded `lift28.py` replay exited 0. It checked 54 transpose-
compatible pairs from 28 projected refinements; all 54 passed. Across
the 504 columns, 36,962 individual sign-vector options remained (1 to
156 per column). This does not impose joint compatibility among the
columns, so it excludes no pair. See `lift28.md`. Exact Python only;
no Lean certification.

### Exact joint block-total consistency search

`joint_column_blocks.py` adds a safe local screen to the 28-edge lift. Each
row-class/column-class rectangle is treated as a bipartite incidence matrix;
the projected sign sums give its row and column degrees, which are checked by
exact Gale–Ryser inequalities. The replay passed all 4,736 rectangles across
all 54 transpose-compatible pairs; therefore this local condition excludes
none of the pairs. It is only a coordinatewise relaxation.

`joint_column_totals.py` then sums the full per-class candidate vectors over
their multiplicities on both sides and searches for one common block-total
matrix. A true sign matrix must yield such a matrix by double-counting each
block, so exhaustive infeasibility would be a valid necessary-condition
exclusion. Domain construction is bounded at 50,000 states and 2,000,000
transitions per Minkowski step; a budget skip is recorded as unknown, never as
infeasible. The capped all-pairs replay completed all 54 pairs. It found
aggregate-total witnesses for 10 pairs
(indices 0, 7, 41, 44, 45, 48, 49, 50, 51, 52); the other 44 exceeded the
explicit state or transition budget and remain unknown. The search visited
87 CSP nodes in total, with largest completed sum-domain size 46,706. No pair
was proved infeasible or excluded. The pair-0 exact witness is printed by the
script and checked for membership on both orientations. These are
Python-exact aggregate certificates only, not realized sign matrices or Lean
results. The star-8 [8,9) graph-level replay remains active and has not
emitted a completion count. The order-23 determinant question remains open.

### Pairwise cross-Gram compatibility filter

`joint_crossgram.py` couples candidate sign sums in two row classes through
their cross-Gram sum over one column class. The forward and transposed
candidate lists induce exact finite sumsets which must intersect in any actual
sign matrix. The self-class case includes the fixed diagonal contribution.
The small formula/helper audits passed: all sign vectors for block sizes 0–6
were checked against the pair-inner-product formula, and bitset sumsets were
compared with explicit sums for every nonempty subset of `{-2,-1,0,1,2}` and
multiplicities 0–4.

The full replay checked 24,859 sumset intersections across all 54
transpose-compatible pairs; every pair passed, so the filter gave no
exclusions. This is a Python-exact necessary condition only, not a global
sign-matrix construction or determinant proof. The star-8 graph-level exact
replay remains active without a completion count.

### Third moments and global Gram equations at 28 edges

OpenAI Codex. Run `python3 -B -X utf8 research-campaign/hadamard/joint_cubic.py`.
The exact Python replay exited 0 on all 54 pairs in both orientations.
The counts include both orientations even when transposition repeats a case.
The interrupted star-8 search has no recovered completion count.

In a column class of width n, let z_i(k) be the sign sum down row class i
in column k. For three distinct classes i,h,l, summing z_i(k)z_h(k)z_l(k)
over k also sums the entrywise triple products of the restricted rows over
all row triples with one row from each class. Given three row sums x,y,z,
the possible sums of their entrywise product are the union of I_n(d,z)
over d in I_n(x,y), with I the pair inner-product support in
`joint_crossgram.py`. Indeed, all intermediate product vectors of sum d
are equivalent by permuting columns, and the third vector can be chosen
after that permutation. Exhaustive checks over every sign triple of lengths
0 through 5 confirmed the formula. Relaxing dependence between row triples,
each triple contributes independently to a repeated sumset. Intersecting
this with the forward column products narrowed 2,170 of 101,894 cubic
domains. Every intersection was nonempty.

For each row-class pair i,h (allowing equality), sum the earlier cross-Gram
block supports over all column classes. The result must contain
4L_ih - s_i s_h + 24 s_i [i=h] by the prescribed class Gram matrix.
Each candidate block contribution v must also allow the other blocks to
sum to that target minus v. All 5,264 equations passed, but this restriction
removed 2,850 values across 576 block domains. The cubic and quadratic
screens were evaluated separately. Neither excludes any of the 54 pairs.
Simultaneous realization by shared column choices remains open. These
checks establish necessary conditions only and have no Lean promotion.

### Fixed-point Gram elimination at 28 edges

OpenAI Codex. Run `python3 -B -X utf8 research-campaign/hadamard/joint_gram_prune.py`.
This exact Python screen rules out pair 52 (zero-based in `collision.cross()`)
conditional on the existing class Gram and `lift28.check` premises. That pair
had previously passed the aggregate-total relaxation. Of the 53 surviving
pairs, 46 lost options and seven stayed unchanged. Counting each vector once
per class and orientation in these survivors, 73,786 options fell to 65,734.
Pair 7 needed two rounds of deletion. Pair 52 fell from 69 options per side
to 55 per side, then failed the reverse equation for classes 0 and 5.
The forward product sums alone without reverse block restrictions left pair
52 unchanged in a separate exploratory check.

For each Gram equation, intersect forward product sums in each block with
the reverse pair-inner-product relaxation. Use prefix and suffix sums to find
all block contributions compatible with the target. Fix one vector in a
block of width n. Its product must extend to such a contribution using n−1
independently repeated choices, including possible repetitions of the fixed
vector. The helper was checked against explicit ordered tuples on four small
supports through multiplicity four. Delete the entire vector on failure.
By induction every true realization retains all its vectors after every
deletion, so alternating both orientations is safe. Termination follows
from strict decrease in total list size on changing rounds. This provides
a necessary-condition exclusion only. No determinant conclusion or Lean
promotion follows. The other 53 pairs still require joint consistency.

### Independent directional and individual-row exclusions

OpenAI Codex. For the 54 one-center pairs, gram_directions.py checked the
squared norms of signed sums of two through four row classes, up to overall
sign, in both orientations until rejection. Only pair 52 failed. On its
forward side use class coefficients (0,1,0,0,0,-1,1). The prescribed Gram
matrix gives 303. Squaring each candidate dot product gives domains
{25,49}, {1}, {25,49}, {1}, {1}, {9,25}, {121} of multiplicities
3,11,1,3,3,1,1. The total is 247+24a+16b for 0≤a≤4 and b in {0,1}.
Neither 56 nor 40 is divisible by 24. The full Python sweep exited zero
and the separately added witness52() replay independently checked the
domains and all ten totals. Direction52.lean verifies just the resulting
arithmetic exclusion in Lean 4.37.0-rc1 with warnings fatal and axioms
propext, Classical.choice, Quot.sound. Input generation remains in Python.

For a row x in class i fix a reverse option w. In block j of width n
exactly (n+σ w_j)/2 entries have sign σ. In those positions a forward
option z requires |z_i−σ|≤s_i−1. For each class h sum σ z_h over all
positions, allowing repeats independently. By the prescribed row Gram
matrix the sum is 24[i=h]−s_h+4d_h, where d_h counts x's neighbors in h.
Class totals bound d_h between L_ih−(s_i−1)(s_h−[i=h]) and L_ih, with
the ordinary simple graph bounds as well. The d_h must sum to the common
degree of class i. These relaxations retain every realization, so deletion
of failed w and iteration on both sides are valid.

The exact Python run of row_neighbors.py exited zero, eliminating indices
0,7,11,22,39,40,41,44,45,48,49,50,51. Pair 52 passed this separate test.
The union leaves 40 pairs for these two screens. These are alternative
certificates within the one-center case already treated by graphs28.py.
The two-center 27-edge star-8 computation was interrupted without a final
count. Its prefilter alone gives no graph exclusion. Publication pending.

### Restartable two-center 27-edge replay

OpenAI Codex. Run `python3 -B research-campaign/hadamard/star8_ranges.py 0 8`.
The ordered catalog of 3,403 shapes has SHA-256
8f6979d7c00b4daa1b8a96bf88548dc965962f54e36aa9005aca3c4f653287fd
on its ASCII Python representation. The range wrapper selects a half-open
slice of this catalog and calls the original run with isolate-kernel pruning
and the compiled integer pivot screen. On [0,8) all eight shapes had duals
and used the nullity screen. The exact Python run exited zero with 14,828
walk refinements, 10,900 graphical, 579,709 graphs and 5,746 exact checks,
with zero survivors. Only this range completed. A digest assertion was
added after this run to prevent combining counts across changed catalogs.

OpenAI Codex. The digest-checked replay [8,16) exited zero. All eight
shapes used the nullity screen. Counts were 6,580 walk refinements,
5,469 graphical, 282,551 generated graphs and 3,063 exact checks with
zero survivors. Combined [0,16) covers 862,260 generated graphs and 8,809
exact checks. Shapes [16,3403) remain pending on this two-center star.

### Sharp alternating completion bound (OpenAI Codex)

Over F₂ let P=[A B] be the first i completed rows, with A square.
Write r=rank P and s=rank A. The first i columns span an r-dimensional
space whose projection onto the first i coordinates has rank s. Hence
the full image has at least r−s dimensions in the kernel of projection
and projects onto r dimensions. Its rank is at least 2r−s.
This is sharp absent further constraints. Split A into a nonsingular
s-block and its radical, then eliminate couplings of the nonsingular
block by simultaneous row and column operations. The remaining cross
block has rank r−s. The free alternating bottom block can be chosen to
be zero after elimination, giving exactly 2(r−s) remaining rank.

With lowest-bit elimination, s counts pivots below i. The optional
--symmetric-bound test uses this fact. Exact Python symmetric_prefix.py
checked all 89,463 distinct prefixes through order six against exhaustive
completion minima, improving the even-rounded r bound 4,332 times.
isolate_nullity.py passed 1,098 graph tests and 3,429 profile/bound tests.
The [8,16) replay with this flag reproduced every count above. No new
shape coverage or Lean claim. Local checkpoint pending GitHub write access.

### Class indicator refinement (OpenAI Codex)

Let U be generated by the completed coordinate vectors and the indicators
of all vertex classes. The adjacency images of the indicators are known
from prescribed neighbor counts modulo two. Choose a basis starting
with a basis of U and use congruence. The same proof gives sharp rank
2r−s among alternating completions with these images, where r is the
dimension of the image of U and s is the restricted form rank. Dependent
generators do not affect these ranks. Exact degree constraints may
increase the minimum. With low pivots, restriction to the completed
coordinates accounts for every pivot below i. The kernel of this
projection has the tail pivots as basis. Its restriction to the remaining
generators has rank equal to the rank of the class parity vectors of
those tail pivots. This yields s in graphs28.py with --group-bound.

Exact Python group_prefix.py tested balanced two-class splits for orders
2 through 6. Of 140,230 distinct prefix/image keys, 27,855 gave stronger
bounds than the bare symmetric test and 6,684 beat the all-ones degree
parity test. Every bound equaled the exhaustive constrained minimum.
isolate_nullity.py again passed all 3,429 comparisons with the new mode.
The digest-checked [16,24) run with --group-bound passed with 3,136 walks,
2,326 graphical, 86,611 graphs and 2,397 exact checks, no survivors.
Combined [0,24) gives 948,871 graphs and 11,206 checks. Remaining
[24,3403) unresolved. No Lean or publication claim.

### Degree saturation and finer indicators (OpenAI Codex)

The optional `--forced-rank` mode of star8_ranges.py strengthens the class
indicator test. First subtract known edges from each vertex's prescribed
counts into each class. Reject impossible counts. Zero or full residual
counts force all corresponding undecided edges absent or present. Repeat
until stable. Within a class, identify vertices that share any undecided
neighbor and take the equivalence closure. For each resulting part P and
row v, either all entries into P are known, or every undecided entry of v
in that class lies in P by construction. Thus the number of neighbors in P
is known in either case. Every completed vertex lies in a singleton part.
The enlarged indicator span contains the previous span, so applying the
alternating completion bound to these images can only increase the lower
bound. Every feasible graph survives the forcing step and supplies those
images. After forcing, the bound may still underestimate the minimum
subject to the exact integer constraints.

Exact Python `python3 -B forced_prefix.py` enumerated all graphs at orders
2 through 6 with balanced two-class splits. Grouping by prefix and full
class demands gave 218,818 distinct keys. The new bound was at least the
class bound and at most the true minimum for every key, strictly improving
42,383 keys and attaining the exact minimum on 217,290. The order-six
counts alone were 212,480 / 41,709 / 210,978. `python3 -B isolate_nullity.py`
passed 1,098 graph tests and 3,429 profile/rank comparisons, including the
new mode against unfiltered enumeration. This Python result adds no star
range coverage or Lean theorem. Recomputing saturation at each prefix may
cost more than the branches saved, so the flag remains optional.

### Four-isolate reverse elimination (OpenAI Codex)

The exact combined replay `python3 -B reverse_star8.py 0 36` passed.
At 27 edges with row degrees counted by (4,1,3,13,2), standard labels
and no even-even edge, the only remaining transpose after prior degree
exclusions has counts (2,2,7,11,0,1). The opposite squared norm is 162.
See reverse_star8.md. The 36 compressed matrices led to 9,816 walks,
6,295 graphic, 4,630 one-mask and 1,679 clique survivors. Only four
walks admitted simultaneous isolate masks on a common graph. The 20
markings gave 44 graph completions, all excluded both modulo 1009 and
by exact integer Bareiss calculations. The direct catalog scan of
star 8 returned zero weighted edge sum for all 3,403 shapes. Thus this
independent route closes the entire star including the previously
unreplayed shapes. This is an informal reduction with exact Python
certificates. No Lean or unrestricted determinant claim. Publication
pending after a8dfd1e.

The same reverse elimination now closes stars 4–9, 11 and 13–16.
Exact Python star27_forcing.py checked all 44 stars. Prescribing an
even-even edge then minimizing residual variance by opposite sorted
pairing of the remaining stubs proves these 11 stars have no such edge.
Compared with the direct replays through star 7, this closes seven new
indices. After including prior results on 0–3 the pending 27-edge
indices are 10,12,17–43. See reverse_star8.md for the exchange argument.

### Closing the two-center 27-edge case (OpenAI Codex)

The remaining 29 stars are excluded under the existing binary Gram
and degree reductions. See center_edge27.md. Prescribing an extra
even-even edge gives strictly negative conditioned surplus at each
of stars 10, 12, 17–19. This puts 10 and 12 in the published transpose
exclusion and fixes the sole even-even edge at 17–19. Grouping by
degree alone retains two matrices there. At 20–43 a weighted residual
test avoiding any assumption of identical center neighborhoods retains
eight matrices. The two cases give 233 and 132 norm-admissible walks.
After isolate masks there are 144 and 56 graph outputs, all rejected
modulo 1009 and by independent exact integer determinant calculations.
Both python3 -B center_edge27.py and python3 -B five_isolates27.py
exited 0. This covers all 44 stars together with 0–3 by direct replay
and 4–9, 11, 13–16 by the previous forcing argument. No new Lean claim.
Open two-center counts 28–35 need separate analyses. Next apply the
degree-label compression to 28. The earlier transpose exclusion was
published at 42ff2d4. The new checkpoint is pending publication.

### Direct degree-label compression at 28 edges (OpenAI Codex)

With exactly two degree-four centers, degree_label28.py screened 16
degree-label profiles. Exact Python replay exited 0. Of 1,808 type
matrices in the energy window, 754 passed the projection bounds
and 306 passed discrete interval testing. Only profiles 0, 11, 12,
13 and 15 survive. These are necessary conditions at coarse degree-label
resolution, without choosing complete center neighborhoods. The full
28-edge case remains open. See degree_label28.md. Next impose opposite
degree profiles and simultaneous sign margins, then walk constraints on
these 306 matrices. This is an informal reduction with exact finite
checks. No Lean certification or publication claim.

### Edge projections at 28 edges (OpenAI Codex)

The previous 306-matrix checkpoint reached GitHub in caaf203.
Exact Python regeneration of label_pair28.json passed. Separate
opposite sign-column budgets prune only 12 of 2,541 pairs. The walk
chord test with graphical constraints eliminates three profiles and
retains 4,320 neighbor lists over 179 matrices. A new two-sided Gram
comparison by projecting unsigned and signed edge incidences onto
type pairs leaves 234 lists over just 33 matrices. See label_pair28.md.
Informal deductions with exact Python, no new Lean verification.
GitHub publication pending. The 28-edge two-center case remains open.

Quantitative slack from rearranging the endpoint values of both
inverse solves further reduces the count to 173 lists on 30 matrices.
The sign tests on individual rows then remove none. Next refine
degree-one vertices by parent class and attack the remaining adjacency
choices within the large class of degree-three vertices.

Leaf and center refinements reproduced in Python. Of 173 neighbor
lists, 160 survive the leaf test. After fixing both center neighborhoods
136 choices remain from 130 lists. It now suffices to enumerate the
internal graph on the 12 or 13 degree-three vertices of type 4.

### Completing the two-center 28-edge case (OpenAI Codex)

The exact Python replay `python3 -B completion28.py` exited 0.
All 375,809 graph outputs from 136 center choices have nonsingular
23R−rrᵀ modulo 1,000,000,007. For a sign realization this matrix
would annihilate a nonzero vector over the rationals. See
label_pair28.md for the coverage proof via splitting cells and
permuting attached leaves. This excludes 28 edges under the existing
binary Gram and degree reductions. The remaining two-center edge
counts are 29 through 35. Next use coarse degree-label projection and
the dual sign equations at 35 edges, where all but three degrees are
three. Informal proof with exact Python only. The earlier compression
is in local e6842f5 following GitHub checkpoint 85f5ecc. Publication
of this result is pending.

### Nearly cubic two-center graphs at 35 edges (OpenAI Codex)

The 28-edge elimination is committed locally. See bulk35.md for the
new exact Python reduction. At 35 edges, 14 profiles give 1,730
energy-compatible matrices and just 55 neighbor lists after the
previous graph and projection tests. Splitting all vertices except
degree-three vertices with zero label yields 86 exceptional assignments.
The cache export passed including checks on fixed incidences.
A direct opposite-profile census became expensive even on the first
profile. Instead seek a singularity test that prunes partial graphs
before enumerating the 873,402,219 expected graph outputs. This is
an informal argument with exact Python, without a Lean proof or
publication claim. The 35-edge case is still open at this stage.

### Completing the two-center 35-edge case (OpenAI Codex)

The exceptional assignment reduction is in local 16c4dfc.
The exact modular replay `python3 -B bulk_mod.py` passed. There
are 37 canonical exceptional assignments after permutation, and
494 recursion states. Python generated the cell transitions and
initial Schur complements. C++ checked 385,454,135 graph outputs
modulo 2³¹−1 without a single zero pivot. See bulk35.md. Separately,
`python3 -B pivot35.py` verified all 86 first-edge rank-one updates
and excluded indices 0 through 38 using just 65,634 recursive nodes.
This second method stalled on 39, as documented in pivot35.md.
Thus two-center 35 edges is excluded under the earlier hypotheses.
The remaining two-center counts are 29 through 34. Next adapt the
walk screening to the larger label supports for even edge counts.
These are informal arguments with exact computation, without Lean
verification. GitHub publication pending.

### Triangle thresholds by Hermite interpolation (OpenAI Codex)

The exact rational comparisons `python3 -B triangle34.py` passed.
Under the binary Gram and record determinant hypotheses, degree at
most four and 34 edges require at least six triangles, improving to
seven with exactly two centers. At 46 edges the bound is 29. See
triangle34.md for all 29–46 counts and the logarithmic trace proof.
The previous two-center elimination at 35 edges has no determinant
threshold. The new triangle argument is informal with exact scalar
checks only. Next bound triangles above from allowed neighbor lists.
Publication pending.

### Completing the two-center 34-edge case (OpenAI Codex)

All 18 profiles replayed in `python3 -B split34.py` with exact cache
comparison. The 187 remaining lists allow at most four triangles by
the new type wedge count. This contradicts the logarithmic trace
threshold in local 0f511fb at record determinant. Independently,
`python3 -B color_mod.py` fixes all edges off one bipartite pair,
generates 2,091 recursion states and excludes all 20,437,876 graph
outputs over 373 assignments by exact C++ modular elimination. Thus
34 edges is excluded even without a determinant threshold. The
--lists, wedge34.py and optional color34.py checks also passed.
See split34.md. These are informal deductions with exact Python
and C++ checks only. Publication pending. The open two-center edge
counts are now 29 through 33. Next try the same projection on even
edge counts 30 and 32.

### Two-center 32-edge exclusion (OpenAI Codex)

Exact Python regeneration via walk_even.py 32 passed the saved cache
comparison, leaving eight lists. typed_cell.py matched all 373 earlier
bipartite recurrences. exclude32.py verified every one of the 44,725
graph outputs and found no possible singular Gram projection. This
excludes 32 edges under the binary Gram assumptions without a record
threshold. See even32.md for the informal coverage proof. Remaining
two-center counts are 29, 30, 31 and 33. The 30-edge cache needs
further reductions. No Lean verification. Publication pending.

### Cubic remainder at 30 edges (OpenAI Codex)

The recovered 30-edge cache passed exact regeneration by
walk_even.py 30. check_even.py passed the dual screen and fixed30.py
counted 148,806 exceptional assignments, totaling 196,215,959,055
unpruned graph outputs. The dual tests exclude profile 20 but
retain 20,528 lists. See even30.md. This is exact Python counting,
without a full modular search or Lean verification. Next seek a
fast valid interval test for partial assignments. Publication pending.

### Certified rounding for partial assignments (OpenAI Codex)

price30.py compiled its C++ integer screen and passed all 148,806
fixed assignments at 30 edges, leaving 77,058 and 141,617,062,437
recursive outputs. The solver proposes vectors numerically. All
decisions use integer inequalities with explicitly bounded products,
including simple-neighbor costs and two residual comparisons.
See price30.md for proofs and scope. No Lean certification. A first
modular attempt on profiles 15,19,20 stopped at a failed pivot.
Next recover every unresolved branch with another prime. Publication
pending.

### Modular inverse-label support (OpenAI Codex)

support_mod.md proves a necessary inequality when an odd divisor
of the inverse-label denominator gives a signed support of twice
its size. support_mod.py passed exact checks for a profile-19
30-edge candidate with singular 23R−rrᵀ. Its inverse label modulo
three violates the new bound by eight. The determinant independently
fails squareness. This is an informal general lemma with exact
Python verification of one example only. Publication pending.

### Nested pairs of cuts (OpenAI Codex)

The interrupted sorted30 scripts passed exact replay. sorted_audit.py
checked 51,620 scalar comparisons. sorted30.py checked 148,806
assignments with 2,184 further upper exclusions and 146 lower
exclusions, leaving 74,728 assignments and 139,527,887,717 graph
outputs. See sorted30.md. The derivation is informal with exact
integer inequalities after numerical trial selection. No Lean claim.
Next seek stronger prices via dual weights on vertices and recover
small-profile modular failures separately. Publication pending.

### Simple-edge dual (OpenAI Codex)

pair_price.md derives a dual lower cost using signed vertex prices
and a penalty for every possible edge with negative reduced cost.
Exact pair_audit.py controls passed all 51,620 comparisons. Full
pair_price.py replay reduced 74,728 assignments to 74,502 and
removed 372,551,006 further outputs. Trial generation is numerical,
final comparisons are exact and the derivation informal.
No Lean certification. Pending publication after the nested cuts.

### Three small 30-edge profiles excluded (OpenAI Codex)

rare30.py completed all 260,084,111 recursive outputs at profiles
15, 19 and 20 on 117 assignments. Two modular misses were exact
singular projected matrices, both excluded by nonsquare determinant.
See rare30.md. This leaves profiles 9, 14 and 18, with 18 the next
smallest. Informal coverage proof and exact Python/C++ verification.
No Lean claim. Publication pending.

### Quotient by exceptional symmetries (OpenAI Codex)

fixed_orbits.py verified that 148,806 assignments have just 34,109
representatives under the stated relabelings, cutting 196,215,959,055
unpruned graph outputs to 85,153,928,671. See fixed_orbits.md.
This is an informal argument with exact counts, independent of the
pricing and dual filters. Next combine all three on profile 18.
Publication pending.

### Profile 18 excluded at 30 edges (OpenAI Codex)

mid_replay.py 0 72 passed all 514,665,654 recursive outputs after
dual tests, symmetry reduction and pricing. In 1,257 independently
reconstructed cases, three projected singularities had square
determinant. mid_square.py checked that each admits only 55 sign
columns satisfying the norm and row-sum identities, with no 23
mutually orthogonal in the inverse Gram form. See mid30.md.
Exact Python and C++ with an informal coverage argument. No Lean
certification. Profiles 9 and 14 remain. Next constrain their five
exceptional rows and columns simultaneously. Publication pending
after 85f5ecc.

### Signed two-sided corner incidence (OpenAI Codex)

corner_count.py and paired_corner.py passed. Under the earlier
hypotheses, profiles 9 and 14 have just five exceptional coordinates
on each side. paired_corner.md enumerates compatible sign patterns
on their union by splitting ten multiplicities between pairs and
complements. The two-sided moment test eliminates 29 of 145
projected types. No further neighbor list has yet been eliminated.
Informal derivation and exact Python checks. Next test simultaneous
adjacency equations on this corner. Publication pending after
85f5ecc.

### Corner adjacency with degree-one neighbors (OpenAI Codex)

corner_transfer.md couples projected fills via AZ−ZB on the
exceptional rectangle. corner_leaves.py eliminated 69 further
neighbor lists at profile 9, representing 417 fixed assignments
and 225,261,150 unpruned recursive outputs. Profile 14 retained
3,871 lists. These reductions can overlap with pricing. Exact
Python with 1,200 subset, 600 feasibility, 2,500 identity and
720 leaf comparisons in transfer_audit.py and leaves_audit.py.
Graph argument informal, no Lean. Next require shared ordinary
neighbor assignments. Publication pending after 85f5ecc.

### Isolated signs constrain the opposite graph (OpenAI Codex)

isolated_corner.md proves the full signed degree split generated
by an isolated row of label two. Graphical realizability of this
split alone gave no further reduction after corner transfer.
Enforcing its leaf restrictions inside the adjacency equations
instead reduced profile 14 from 30,184 to 22,215 paired fills.
isolated_corner.py and isolated_filter.py passed. isolated_audit.py
checked 52,625 small tuples directly. Exact Python, informal proof,
no Lean. Next count opposite graphs via the three signed degree
subproblems. Publication pending after 85f5ecc.

### Opposite marked graphs counted (OpenAI Codex)

isolated_count.md counts the graph completions from the profile
14 isolated row. The 22,215 surviving paired fills project to 32
marked types after exceptional symmetry. Exact Python enumeration
of permutation cycle choices gives 44,432,755,231 marked graph
classes, with identity counts checked separately and 52,625 small
degree controls. This relaxation does not assert any sign matrix
exists. Next impose the remaining four exceptional rows. Informal
argument, no Lean. Publication pending after 85f5ecc.

### Projected Gram with five fixed columns (OpenAI Codex)

corner_gram.md shows that the two aggregated ordinary sums of
each exceptional column are determined by its signed corner and
the opposite exceptional graph. The resulting centered Gram
inequality rejects a further profile 9 list outside the 69 leaf
rejections. At most 16,470 lists remain there. corner_gram.py
and gram_audit.py passed exact Python checks. No Lean claim.
Next impose the full ordinary incidence signatures. Publication
pending after 85f5ecc.

### Simultaneous isolated signs and leaf counts (OpenAI Codex)

isolated_leaves.py passed, reducing profile 14 to 3,497 lists
from 3,871. At profile 9 the combined test gives no additional
rejection beyond the 69 leaf exclusions. See isolated_corner.md.
The independent basic transfer replay at profile 9 also completed,
retaining 541,936 of 1,119,122 paired fills across 68 projected
types. These are exact Python checks with informal coverage.
Publication pending after 85f5ecc.

### Ordinary attachment totals (OpenAI Codex)

corner_stubs.md uses exact subset sums of ordinary attachment
vectors against every exceptional column. corner_stubs.py
--compare passed. Intersecting with the earlier leaf and isolated
tests retains 16,452 profile 9 lists and 3,479 profile 14 lists,
including the earlier centered Gram exclusion. stub_audit.py
passed 1,600 direct checks. Informal coverage, exact Python,
no Lean. Next couple the totals across columns. Publication
pending after 85f5ecc.

### Attachment conservation across columns (OpenAI Codex)

corner_total.py retained 16,453 lists at profile 9 and 3,447 at
profile 14 before intersection with the prior leaf checks. See
corner_total.md for conservation of the ordinary incidences and
300 direct controls. Also isolated_removed.py verified that the
374 profile 14 leaf rejections represent 1,492 assignments and
1,931,059,092 unpruned graph outputs. Overlap with pricing remains
possible. Exact Python, informal proof, no Lean. Next impose Gram
positivity of the attachment counts and sign masks jointly.
Publication pending after 85f5ecc.

### Joint transpose assignments (OpenAI Codex)

stub_gram.md couples the 11-vector Gram of attachment codes and
positive column masks to a simultaneous assignment. The Gram check
alone retained 16,453 and 3,447 on profiles 9 and 14. Matching
the masks simultaneously retained 3,444 on profile 14. The profile
9 assignment replay is running. Exact Python with 200 Gram trials,
200 negative controls and 300 direct permutation checks. Informal
proof. Next enforce the individual adjacency equations with the
same signatures. No Lean certification. Publication pending.

### Common fill and signed adjacency checks (OpenAI Codex)

The profile 9 matching replay completed with 16,442 lists surviving
of 16,540. stub_joint.md restores the individual adjacency scopes,
including leaf counts, at a common pair of fills with the matching
condition. This retains 3,444 of 3,871 on profile 14, unchanged.
Exact Python with 2,000 signed digit checks. Informal proof, no Lean.
Next enforce that the very same assignment witnesses the individual
adjacency equations. Publication pending after 85f5ecc.

### Individual row realization (OpenAI Codex)

stub_exact.md distinguishes the exceptional vertices within repeated
groups. A single assignment of masks and neighbors must support every
row of q. Exact Python replay retained 3,441 of 3,871 at profile 14,
down from 3,444. The explicit oracle checked 240 small cases. No Lean
claim. Next require each ordinary sign row to extend the corner.
Publication pending after 85f5ecc.

### Central row candidate sets (OpenAI Codex)

ordinary_row.md gives all sign choices on one row compatible with
the five exceptional Gram constraints by subset lookup. Among
26,525 sampled profile-14 mask and neighbor tests, 188 were impossible
and four forced a unique row. Exact Python controls on 64 direct
dot products. This sample does not remove any full list. The slower
joint-profile-9 search was stopped before the first 500 lists, so
only the preceding matching comparison is reported there. Next
couple these row tests to the same exceptional assignment.
Publication pending after 85f5ecc.

### Opposite attachment classes (OpenAI Codex)

opposite_slots.md and balanced_slots.md give an exact completion
test under homogeneous ordinary class capacities. A cyclic allocation
constructs balanced residual degrees, and within-class edge switches
prove the necessity of the balancing test. Exact Python controls
cover 61,002 simple and 2,191,833 bipartite degree sum vectors
and 800 signed capacity comparisons. The two separate --ordinary
and --slots profile-14 replays each left 3,441 lists. The stronger
--complete run is active. Informal argument, no Lean. Next constrain
the cuts on ordinary graph completions. Publication pending.

### Residual graph energy and second walks (OpenAI Codex)

slot_energy.md and slot_walk.md retain all ordinary opposite
attachments by mask class. The exact energy and five exceptional
neighbor sums use the same copies as the residual graphical test.
slot_energy_audit.py passed 23 positive and 382 negative energy
tests. slot_walk_audit.py passed 500 labeled subset systems with
negative controls, 400 incidence tests and all 20,496 list indices.
Full --energy and --walk profile 14 replays are underway. Separate
slot_product.md derives the required edge product from the known
neighbor moments. slot_product_audit.py checked the residual graph
recurrence using 3,285 signed graphs, 3,061 positive tests and
2,460 negative controls, plus 20,496 input lists. Informal proofs
and exact Python only. No new list exclusion yet claimed. Next
couple the product with the walk and energy tests. Publication
pending after 85f5ecc.

### Coupled edge demand (OpenAI Codex)

The --product option in stub_exact.py now requires the energy,
five walk sums, cross-edge contributions and residual edge product
on the very same opposite graph state. slot_coupled_audit.py
passed 43 positive and 843 negative exact checks by direct labeled
enumeration. The revised slot_walk_audit.py again passed all 500
subset, 400 incidence and 20,496 list tests. No Lean changes.
The slower profile replays are incomplete. Next test central
ordinary-column extension against the same masks. Publication
pending.

### Local walk requirements (OpenAI Codex)

slot_local.md extends the five exceptional requirements to all
23 coordinates of By using exact subset sums and a residual
graph search with per-vertex demands. The --local option also
retains the common product, energy and all previous --walk
constraints. slot_local_audit.py passed 200 positive and 400
negative graph comparisons, 100 column tests and eight integrated
synthetic controls. The coupled and walk audits passed again.
The --energy and --walk runs each retain 416 of the first 500
profile-14 inputs. No global improvement claimed. No Lean.
Next constrain the squared norm of Zᵀh with the same assignment.
Publication pending.

### Profile 14 energy replay (OpenAI Codex)

The full python3 -B stub_exact.py 14 --energy run passed with
3,424 of 3,871 lists retained. The stronger joint criteria thus
exclude 17 additional lists relative to --slots. This is exact
Python evidence. No Lean changes. The --walk replay continues.
Publication pending.

### Energy of the second walk (OpenAI Codex)

slot_norm.md and stub_exact.py --norm compute attainable squared
norms of Zᵀh on the A list by exact cell edge products and require
one such value on the B graph used for the local equations.
slot_norm_audit.py passed 10,322 labeled type-list checks.
slot_local_audit.py passed the previous tests plus 1,000 residual
norm and 16 synthetic coupling checks. The coupled and walk audits
also passed again. No new global reduction yet, no Lean. Next
couple h sums across exceptional columns on the A side. Publication
pending.

### Joint ordinary mask assignments (OpenAI Codex)

slot_cross.md and stub_exact.py --cross enforce all exceptional
second walk totals on a common assignment of h and attachment
codes to A masks. slot_cross_audit.py passed 400 labeled cases,
200 signed checks and four synthetic graph cases. The local and
coupled audits still pass. No Lean or additional global exclusion
claimed. Next couple this assignment with exact individual
exceptional adjacencies. Publication pending.

### Simultaneous A incidence and walk witness (OpenAI Codex)

slot_joint.md and stub_exact.py --joint require the very same
ordinary A assignment to satisfy individual exceptional adjacency
counts and walk demands. The --ordinary option can also enforce
central row feasibility. slot_joint_audit.py passed 172 positive
and 828 negative comparisons plus 100 guaranteed feasible cases.
slot_cross_audit.py passed again with eight new coupled controls.
Exact Python and informal only. The larger --walk replay remains
active. Next improve the speed of the initial walk tests.
Publication pending.

### Factored ordinary energy (OpenAI Codex)

slot_balance.md derives the ordinary baseline sums from grouped
incidence counts and prunes all five walk targets simultaneously
before individual assignment. The --balance option preserves the
original --walk path as a separate comparison. The new audit
passed 1,000 direct mass checks and 2,000 balance comparisons.
No Lean or new list reduction claimed. The early-pruning replay
of the first 500 profile 14 lists is underway. Next impose a
common pair overlap matrix. Publication pending.

### Exceptional overlap table (OpenAI Codex)

slot_overlap.md adds --overlap, an exact five-site common-neighbor
table test with a three-by-two interval reduction. A small abstract
counterexample passes the earlier balance and fails this refinement.
The audit passed 114 positive and 786 negative matrix comparisons,
100 graph tests and the strictness example. The balance audit
passed again. No Lean or new list exclusion claimed. Next impose
residual graphical or higher-intersection requirements on the
table. Publication pending.

### Ordinary realization of exceptional overlaps (OpenAI Codex)

slot_residual.md derives an exact test for the grouped walk and
energy projection including actual exceptional neighborhoods
and residual graphicality. Use --residual to add it before the
individual assignment in stub_exact.py. The independent Python
audit passed 311 positive and 289 negative labeled comparisons
plus a strict example beyond overlap. The overlap and balance
audits passed again. No new profile exclusion or Lean result
claimed. Next exploit the isolated row to split every residual
graph obligation by sign. Publication pending.

### Ordinary realization retaining the isolated sign (OpenAI Codex)

slot_signed.md adds the --signed projection using the isolated
row's shift to specify positive neighbor counts. Every retained
class assignment must realize its internal and bipartite degree
sequences while meeting energy and walk demands. Independent
Python enumeration passed 244 feasible and 156 infeasible examples,
all feasible without the signs. The unsigned residual audit passed
again. No new profile exclusion or Lean claim. Next compare with
the individual-mask test and specialize the sign margins on the
degree-five vertex. Publication pending.

### One graph for all isolated transpose columns (OpenAI Codex)

slot_paired.md and --paired refine the joint assignment by requiring
one residual ordinary A graph for h and every isolated-column sign.
The exact audit passed 849 positive and 151 negative cases, all
separately feasible by coordinate, and two integrated controls.
slot_joint_audit.py and slot_cross_audit.py passed again. Informal
and Python only. No actual profile reduction claimed. Next force
the norm on this same residual graph. The cutoff at 60dcc3e was
published via b9a7b71. These changes are pending publication.

### Coupled graph and second-walk norm (OpenAI Codex)

slot_paired_norm.md and --paired-norm require a common A realization
for ordinary margins, sign demands and the edge product corresponding
to the norm used by B. Exact Python checks passed 612 positive and
750 negative comparisons, including 184 strict rejections, plus
600 norm decompositions and 15 joint prices. The paired, joint and
cross audits passed again. Informal, no new Lean or profile result.
Next compare actual profile prefixes with the older energy test.
Publication pending.

### Central row constraints on the ordinary graph (OpenAI Codex)

slot_bridge.md and --bridge use Zy and the five exceptional columns
of AZ−ZB to attach a finite list of allowed neighbor counts to each
ordinary row. These lists must hold on the graph realizing the norm
and signed margins. Exact Python passed 500 feasible and 500 infeasible
labeled graph comparisons, 250 feasible and 249 infeasible direct
margin tests, plus the paired norm and cross audits. The first 81
profile 14 lists were already rejected by energy, so the same failures
under --paired are not new. No Lean change. Next enforce row products
between the candidate central rows. Publication pending.

### Full central rectangle search (OpenAI Codex)

slot_rectangle.md retains actual sign rows in the graph recursion.
A full solution gives the row Gram, and the opposite Gram is then
binary by an informal norm and trace argument even without assuming
invertibility. The --rectangle option requires all pairwise dot
products. Exact Python passed 350 feasible and 550 infeasible small
row families by direct sign enumeration, plus the bridge and cross
audits. No full profile reduction or Lean promotion claimed. Next
exploit pair compatibility earlier in the grouped search and test
the first surviving lists. Publication pending.

### Both orientations of the central rectangle (OpenAI Codex)

slot_arc.md adds --arc with column lists and propagation from both
sides. Nonsingularity forces the guessed exceptional B neighborhoods
for a full rectangle. Exact Python passed 1,000 small rectangle
checks, an inconsistent stable example, and 88 transposed column
domains containing 9,821 masks by direct sign enumeration. No Lean
or real profile count claimed. Profile 14 list 82 survives --bridge
--signed. Next exploit simultaneous bit support in pairs of columns.
Publication pending.

### Pair support and residual degree intervals (OpenAI Codex)

slot_arc_pair.md adds --arc-pair and deletes each proposed row
or column lacking compatible two-bit choices or enough potential
neighbors. Of 500 small exact tests surviving bit propagation,
276 were feasible and 224 were rejected. The former stable
two-by-two obstruction is detected. No Lean or profile count.
Next couple the partner counts across different mask types.
Publication pending.

### Neighbor attributes on both axes (OpenAI Codex)

slot_arc_walk.md and --arc-walk refine each row and column option
with a simultaneous six-coordinate sum over its candidate partners.
Python passed 500 subset comparisons, 338 feasible and 162 infeasible
margin checks, and two integrated controls. Previous pair tests
passed again. This remains an informal reduction. No new profile
or Lean result. Next test consistency between different sites'
candidate neighborhoods. Publication pending.

### Reciprocal neighborhood implications (OpenAI Codex)

slot_reciprocal.md and --reciprocal propagate individual edge
requirements implied by the vector sums. Exact Python verified
500 consensus sets, 394 feasible and 206 infeasible sign systems,
and an explicit strict rejection with a nearby feasible control.
No extra rejection among these 600 random systems. The walk and
pair audits passed again. Informal, no Lean or new profile claim.
Next use sum identities across candidate neighborhoods.
Publication pending.

### Shared binary equations for both sign orientations (OpenAI Codex)

slot_arc_parity.md adds --arc-parity to propagate the ordinary sign
bits and alternating adjacency moments in one linear system.
Python passed 119 positive and 381 negative direct affine tests,
300 graph and matrix controls, a strict example beyond reciprocal
propagation and the prior reciprocal audit. Informal, no Lean or
profile count. Lists 82 and 83 survive --bridge --signed. Next
retain odd-prime constraints and exact integer moment targets.
Publication pending.

### Odd-characteristic graph constraints (OpenAI Codex)

slot_ternary.md and --ternary put the sign choices and ordinary
edge variables from both orientations in a shared affine system
modulo three. Exact Python passed 156 positive and 344 negative
scalar comparisons, 300 graph controls, and one strict rejection
beyond --arc-parity. The binary audit passed again. No profile
count or Lean promotion. Next retain integer cut symmetry and
higher moments. Publication pending.

### Projected Gram moments over the integers (OpenAI Codex)

slot_integer.md derives exact entries of UᵀGU from constant signed
products across opposite lists. The --integer mode filters options
by attainable integer sums. Python verified 226 positive and 274
negative scalar supports plus 6,779 full and 475 partial targets
on 300 sign families. Ternary audit passed again. No profile count
or Lean change. Next use projected opposite neighbor sums to fix
entries of VᵀV. Publication pending.

### Quadratic moments coupled across the two axes (OpenAI Codex)

slot_quadratic.md adds --quadratic and couples row neighbor-sum
products to opposite column margins by exact rational projections.
Python checked 900 identities on integral synthetic Gram controls,
100 perturbed margins and two elimination cases. The integer audit
passed again. No Lean or profile result. Next retain unprojected
products using shared undirected edge variables. Publication pending.

### Both full off-diagonal Gram systems (OpenAI Codex)

slot_gram.md adds --gram and appends all signed pair products to
the shared ternary edge system. Python checked 4,094 packed vectors,
300 two-axis integral Gram controls and 300 altered degrees. Of the
altered degrees 198 survive the ternary filter alone. Earlier ternary
audit passed. No real list count or Lean update. Next lift the pair
equations to modulo four using the fixed positive counts. Publication
pending.

### Shared ordinary edges modulo four (OpenAI Codex)

slot_mod4.md adds --mod4 using positive intersections and a triangular
module test with nonunit pivots. Exact Python passed 248 positive
and 252 negative affine cases, 300 rectangular controls and their
degree perturbations, and three pivot checks. Ternary and Gram
audits passed again. No list count or Lean claim. Next retain
products of pairs of site choices across the two orientations.
Publication pending.

### Residual prices counted on profile 14 lists (OpenAI Codex)

price_energy.md intersects the pricing and corner test domains.
Exact Python and C++ replays found 1,368 of 3,871 lists with no
unexcluded fixed assignment. At most 2,503 remain before intersection
with the earlier 3,424 energy survivors. This repurposes an existing
assignment screen. No Lean result. Next count the intersection
and strengthen the price by rescaling active coordinates. Publication
pending.

### Amplified active contrast (OpenAI Codex)

price_shift.md gives an upper Gram test by rescaling active
coordinates about their mean. The exact test uses integer
comparisons after approximate trial selection. Python verified
38,715 finite identities. The profile-14 C++ replay removed 17
further representatives and 15 whole lists, leaving 2,488 before
matching energy. The profile-9 run is active. No Lean update.
Next optimize the inactive trial coordinates. Publication pending.

### Profile-14 energy intersection (OpenAI Codex)

Recovered the complete price_energy.py --cross replay. Of the 1,368
lists excluded by the original pair prices, 1,178 pass energy
and 190 fail energy. The intersection leaves at most 2,246 of
3,871 lists, with common witnesses still untested. Exact Python
and C++ after approximate price proposals. No Lean promotion.
Next intersect the shifted and affine exclusions. Remote b9a7b71.

### Continuous contrast amplification (OpenAI Codex)

price_plane.md minimizes the price along an affine trial line
by a discriminant test. Projecting out arbitrary inactive shifts
and a common active shift removes one additional whole profile-14
list, leaving 2,487 by pricing alone. Exact C++ with Python
replay and independent checks of 26,859 discriminants and 3,948
identities. Profile 9 running. No Lean. Remote b9a7b71.

### Intersecting amplified prices and energy (OpenAI Codex)

price_intersection.py replayed both profile-14 amplified prices
against the prior 2,246 intersection. Of 16 new whole-list
exclusions, 12 passed energy. The combined count is at most 2,234.
Exact Python/C++ after trial proposals. No Lean. Next vary active
coordinates individually. Publication pending after b9a7b71.

### Nearest-neighbor tilt (OpenAI Codex)

price_tilt.md moves each trial coordinate using the local edge
loss gradient and recomputes all cost certificates. Exact Python
51,620 price checks and C++ profile 14 replay passed. Pricing
alone now retains 2,479 lists, down eight. Energy overlap pending.
No Lean update. Remote b9a7b71.

### Tilt and energy (OpenAI Codex)

price_tilt_cross.py confirmed that all eight extra list exclusions
pass the original energy screen. This leaves 2,226 joint survivors.
Exact Python only. Next exploit degree-three cut bounds in a
minimum-cost residual realization. Remote b9a7b71.

### Five-edge frontier (OpenAI Codex)

price_cut.md proves informally that each prefix cut of a suitable
optimal sorted squared-distance residual realization has width
at most five. Exact Python checked all seven six-edge blocking
maxima and 4,084 dynamic-program minima against enumeration of
12,910 graphs. Next implement the threshold version on profile
14. No Lean claim. Remote b9a7b71.

### Exact frontier and adaptive trials (OpenAI Codex)

price_frontier.md records 2,043 feasible and 3,413 impossible
small degree vectors plus 100 tied tests checked by exact Python
and C++. The frontier lowers the profile 14 joint upper bound
to 2,222 lists. price_exchange.md adds eight adaptively proposed
trials, checked by integer threshold tests. Before energy the
combined pricing chain retains 2,456 of 3,871 lists. Exchange
overlap pending. No Lean update. Remote b9a7b71.

### Sharp five-edge obstruction (OpenAI Codex)

price_sharp.md classifies a width-five cut in a tie-broken
optimum via 1,478 exact Python configurations and an informal
rewiring proof. It forces a consecutive component of degree
pattern 333133 or its reverse. A concrete six-site example has
optimum 2,924 versus 2,974 under a width-four cap. Next implement
four-stub states plus that component as a special transition.
No Lean update. Remote b9a7b71.

### Energy replay and four-stub implementation (OpenAI Codex)

All 23 lists removed by frontier and exchange pass the previous
energy screen, so the joint upper bound on profile 14 is now
2,203. price_four.py verifies 1,196 exact agreements with the
five-stub algorithm, including consecutive exceptional components.
Next bound the inverse Gram residual jointly with incident edge
costs. No Lean update. Remote b9a7b71.

### Contrast amplification on profile 9 (OpenAI Codex)

The price_shift.py replay completed for all 16,540 lists, removing
117 more representatives and lowering the pre-energy count from
9,742 to 9,650. Exact Python/C++ tests after floating proposals.
The plane replay is still in progress. No Lean update. Remote b9a7b71.

### Residual star prices (OpenAI Codex)

price_star.md combines incident contrast and inverse Gram
residual costs before applying budget and reciprocal incidence
constraints. Exact small graph tests retain all 2,038 nonzero
feasible degree vectors at optimum and reject 787 just below.
Profile replay pending. No Lean update. Remote b9a7b71.

### Star replay (OpenAI Codex)

Profile 14 price_star.py completed with two additional list
exclusions. price_star_cross.py confirms both were energy survivors,
so at most 2,201 lists remain. Exact Python/C++ only. Next refine
the residual on active vertices by degree. Remote b9a7b71.

### Lower Gram dual (OpenAI Codex)

price_lower.md derives a degree-sensitive centered star inequality
for the lower Gram test. Exact rational checks passed on 838 graphs.
Profile 14 Python/C++ replay eliminated 32 additional representatives
and 22 lists, leaving at most 2,432 lists before energy. No Lean
claim. Next combine upper and lower local prices. Remote b9a7b71.

price_lower_cross.py completed with 18 additional exclusions after
energy, bringing the profile 14 upper bound to 2,183. Exact Python.

### Plane replay (OpenAI Codex)

price_plane.py completed profile 9, removing 16 representatives
across seven more whole lists. Exact Python/C++ leaves at most
9,643 lists before energy. No Lean claim. Remote b9a7b71.

### Simultaneous prices (OpenAI Codex)

price_joint.md combines upper and lower local costs with reciprocal
incidence. Exact Python/C++ audits retained all 1,558 small witnesses
but the profile 14 replay found no new exclusions. Next strengthen
the tangent and use price transfers on shared edges. No Lean update.
Remote b9a7b71.

### Stronger diagonal and incidence transfers (OpenAI Codex)

price_diagonal.md improves the lower matrix coordinate bound using
known neighbors. price_diffuse.md equalizes reciprocal option costs
while preserving every completion price. Exact Python/C++ checks
passed all 66 budgets and 2,038 optimal witness costs. Profile 14
drops 2,432 → 2,423 → 2,335 lists before energy, with 4,122 surviving
representatives. Energy replay pending. Next try stronger dual
propagation. No Lean claim. Remote b9a7b71.

price_diffuse_cross.py confirmed six diagonal and 77 transfer
exclusions survive the energy test, leaving a joint upper bound
of 2,100 lists on profile 14. Exact Python. Remote b9a7b71.

### Simultaneous endpoint transfers (OpenAI Codex)

price_block.md conditions every other site's cheapest price on
the complete center option. Exact Python/C++ retained all 2,038
small optima and excluded 64 additional tight failures. Profile 14
falls to 2,323 lists before energy. Next use vector tangents to
separate high and low residual costs. No Lean update. Remote b9a7b71.

price_block_cross.py confirmed nine new exclusions after energy,
so at most 2,091 lists remain on profile 14. Exact Python.

### Nonuniform dual (OpenAI Codex)

price_vector.md replaces the common scalar tangent with an arbitrary
centered coordinate trial. Exact rational checks passed 2,514 cases.
The profile 14 C++ replay removed list 503, leaving 2,322 before
energy. Next test consistency under additional fixed edges.
No Lean claim. Remote b9a7b71.

price_vector_cross.py verified that 503 passes energy. The joint
upper bound is now 2,090 lists.

### Reconditioning on candidate edges (OpenAI Codex)

price_condition.md excludes each pair failing the repriced Gram
tests with that pair made fixed. The independent colored oracle
retained 2,038 optimal assignments and rejected 379 smaller budgets.
The profile 14 Python/C++ replay eliminated 106 whole lists, leaving
2,216 before energy. Next restrict all star domains to the allowed
edges and require an actual graph on the support. No Lean claim.
Remote b9a7b71.

price_condition_cross.py confirmed 95 new eliminations after energy.
The joint upper bound falls below two thousand to 1,995 on profile 14.
Exact Python, no Lean update.

### Restricted support and repricing (OpenAI Codex)

price_domains.md proves the diagonal estimate survives forced
complete-star updates. Exact Python/C++ support search agrees
with all 137,544 small oracle instances. Two representatives
fail support and 23 fail restricted-domain pricing, leaving 2,199
lists before energy. The single-build refactor preserved all
six generated translation units byte for byte, checked by
price_sources.py. Next branch on one complete star. No Lean update.
Remote b9a7b71.

price_domains_cross.py found 15 additional energy-compatible
exclusions. The joint profile 14 upper bound is 1,980. Exact Python.

### Complete-star branching (OpenAI Codex)

price_branch.md tests every completion of a chosen incident star
before repricing reduced demands. Independent exact support audit
passed 137,544 cases. Profile 14 exact Python/C++ removed 58
representatives and 32 lists. price_branch_cross.py found 27
additional exclusions after energy, lowering the bound to 1,953.
Next extend to bounded recursive search and test complete Gram
determinants. No Lean claim. Remote b9a7b71.

### Recursive tests (OpenAI Codex)

price_recursive.md uses bounded star descent ending at a necessary
Schur congruence. price_twins.md reduces complete neighborhoods to
initial segments of active twin classes. Both exact Python/C++
oracles on synthetic supports passed 48,146 positive and 89,398
negative cases, plus regular controls. Actual profile 14 replay
of the 96-node screen is underway. No full-profile conclusion
for these two tests yet. No Lean claim. Remote b9a7b71.

### Active inverse correction (OpenAI Codex)

price_resolvent.md uses a free supported correction in the upper
Gram test and a second tangent parameter. Exact rational Python
checked 4,190 comparisons, improving the bare edge loss in 4,062.
The C++ replay generator compiled with warnings fatal. Profile
comparison pending, no new list count. No Lean claim. Remote b9a7b71.

### Inactive scaling (OpenAI Codex)

price_jacobi.md improves the diagonal pointwise by shrinking
inactive sites with no active incidences. Integer and exact
rational implementations matched all 200 sampled assignments.
The rounded penalty decreased on 407 coordinates on profile 9
and 569 on profile 14. This does not imply a new profile bound.
No Lean update. Remote b9a7b71.

### Two exact variational formulas (OpenAI Codex)

price_currents.md gives an informal two-sided characterization of
the inverse equation at order 23. A scalar shift α=2/9 cancels all
unknown-edge dependence in a global square, leaving arbitrary
unoriented pair trials with local star costs. Oriented currents
give the other side. Exact price_currents.py verified 1,104 graph
instances and 763 cancellation checks by rational arithmetic.
Next use the unconstrained trials to couple upper and lower star
domains. No Lean or profile count change. Remote b9a7b71.

### Recursive replay (OpenAI Codex)

Exact price_recursive.py passed all 7,312 representatives at
profile 14, removing 83 additional representatives across 54
whole lists. The 96-node budget leaves 2,113 lists before energy.
price_recursive_cross.py finds 40 of those new eliminations pass
energy, reducing the joint bound to 1,913. No Lean promotion.
Profile 9 domain replay ongoing. Remote b9a7b71.

### Edge stationarity (OpenAI Codex)

price_stationary.md adds two-sided local gains from simultaneous
current updates, including gains on fixed edges. Unknown edge
coefficients remain independent of the completion. Exact Python
checked both steps on 1,094 graphs, attaining both equalities at
the optima and improving all perturbed controls. Next implement
the nearest-neighbor star comparison. No Lean promotion or
profile reduction claimed. Remote b9a7b71.

### Neighbor contrast (OpenAI Codex)

price_nearest.md retains the full Laplacian remainder at the
active correction. Sorted conditional fields give the least
admissible edge cost for each incident option. Exact Python/C++
passed 2,038 optimal controls and rejected 1,101 one-below
budgets. Replay pending. Next couple the incident differences
through their common gradient. No Lean claim. Remote b9a7b71.

### Coupled contrast series (OpenAI Codex)

price_gradient.md expands the active minimum into nonnegative
Laplacian and gradient squares. A scalar tangent permits separate
neighbor choices while retaining a common penalty. Exact Python
checked 838 five-step telescoping identities and exact limiting
minima. The C++ gradient screen accepted 2,038 optimum controls and
excluded 117 one-below budgets under the new objective. No global
profile claim or Lean promotion. Next exploit the complement
of the active subspace. Remote b9a7b71.

### Nearest replay (OpenAI Codex)

price_nearest.py passed the exact profile 14 replay and removed
30 lists relative to complete-star branching. price_nearest_cross.py
finds 25 of those outside recursive cuts and 21 which survive the
energy test, giving a joint bound of 1,892 lists. No Lean update.
Next seek a sharp full spectral bound. Remote b9a7b71.

### A full spectral bound (OpenAI Codex)

price_spectral.md gives a uniform floor n+1−4Δ above the edge
threshold M≥Δ(n−4Δ), sharp for binary order 23 at 28–30 edges.
Shifting a weighted adjacency estimate strengthens T>9.39I for
the conditioned profiles 9 and 14. Rational price_spectral.py
passed both degree encodings, margins and three sharp controls.
No Lean promotion. Next derive uniform inverse residual bounds.
Remote b9a7b71.

OpenAI Codex. Refined conditioned floors 9.391 and 9.408 for
profiles 9 and 14 with a residual error bound in price_spectral.md.
Exact price_spectral.py passed. Informal argument, no Lean change.
Last confirmed remote af31fdb.

OpenAI Codex. price_hubs.md gives a two-dimensional Schur test
after fixing both degree-four stars. Exact price_hubs.py passed
315 and 195 patterns at floors 9.641 and 9.644 for profiles 9
and 14. Both fail 0.001 higher in the relaxation. Next condition
additional edges near the shared neighbors. Informal proof with
exact Python arithmetic, no Lean change. Last remote d4f1009.

### Spectral floors by overlap of the two degree-four neighborhoods

OpenAI Codex. price_overlap.py partitions the price_hubs.md Schur
tests by hub adjacency and common-neighbor count. Across all 510
patterns the only group in either profile attaining the previous
worst thousandth has nonadjacent hubs and exactly three common
neighbors. For adjacent hubs the strict floors rise to 10.089
and 10.047 respectively. Thus for these branches the error in
the inverse quadratic form above its trial value is strictly
below one tenth of squared residual for nonzero residual, by
price_spectral.md. No claim of graphical realizability or extra
eliminations. Exact Python tests passed all 18 groups, including
failure at the next thousandth for each relaxed group. Informal
argument. Last remote b888d10.

OpenAI Codex. price_extend.md encloses the optimal full-graph
spectral floors for profiles 9 and 14 in (9.672241,9.672242]
and (9.701081,9.701082]. Exact price_extend.py replay passed
all 510 hub patterns with explicit upper witnesses. Graph
coverage informal, no Lean change. Next test whether every
minimizer has the observed component structure. Remote dd502a4.

OpenAI Codex. price_unique.py exhausts the upper endpoints and
finds exactly one extremal graph up to isomorphism per profile.
Both determinants are nonsquare. This strengthens the thresholds
for actual sign Grams. Further search at 9.672250 and 9.701100
hits unresolved cubic components. Next factor their determinants
separately. Informal coverage argument, exact Python. Remote a038d80.

OpenAI Codex. price_square.md and price_square.py continue the
degree search through all cubic remainders. For realized sign
Grams the strict floors rise to 9.672500 and 9.701300. Each
search retained 30 complete leaves with 20 determinant values,
none square. Exact Python replay and both earlier spectral
scripts passed. Coverage informal. Remote 9bf6ab2.

Wider exact square screens excluding 20048 and 2625 leaves give
λmin > 9.675 and > 9.704 respectively under the same realizability
hypotheses. Python enumeration with informal coverage proof.
Next factor cubic tails to avoid repeated determinants. Remote 39a40fd.

price_tail.py independently recombined cubic determinant factors
for both wider screens. Counts reconcile at 20048 and 2625.
Exact Python, informal rank-one argument. Next reduce the cost
of spectral pruning away from cubic tails. Remote e6ddbdc.

price_tail.py at 9.705 excludes profile 14 through that endpoint
by exact integer determinants. Same conditional graph hypotheses.
Last confirmed remote 2247410.

Bareiss search at 9.706 excluded every remaining square in
profile 14. Exact Python counts recorded in price_tail.md.
price_bracket.py checks 1175 Schur decisions on two smaller
windows against exact Bareiss, all matched. Next extend with
the two-sided integer bracket and modular square tests.
Remote fba865a.

price_residues.py checked all 58 small-window residue witnesses
against exact determinants. The larger replay at 9.706 gave
35616 modular witnesses, 40 direct determinant fallbacks and
the earlier cubic counts. Next larger windows. Remote 9bd634d.

9.676 for profile 9 passed price_residues.py, 37289 complete
graphs without a cubic remainder and only eleven requiring
direct determinants. Exact integer computation with informal
coverage. Remote 700060b.

Profile 14 passes the exact residue screen through 9.707.
triangle_ray.md derives record-conditional minima of 4 and 5
triangles on profiles 9 and 14, with further restrictions at
equality. Rational bounds checked by triangle_ray.py. Graph
deduction informal. Next constrain degree mixing. Remote 18a3c87.

OpenAI Codex. triangle_lists.py checks all 20411 retained lists.
At the record threshold each needs at least five triangles, and
178 profile 9 and 3798 profile 14 lists need at least six. No
wedge upper bound rules out a list yet. Exact Python with informal
conditional argument. Next use fixed edges to sharpen the remaining
73 profile 14 lists. Last confirmed remote 7491829.

OpenAI Codex. Under the retained list and sign realization
hypotheses at the record threshold, profile 14 needs at least
six triangles. triangle_fixed.py passed 4822593 search nodes,
99901 five-triangle completions and 32 direct nonsquare tests.
An early incidence cutoff missed edges at saturated neighbors.
The corrected cutoff allows either endpoint to be active. Exact
Python and C++ with informal proof in triangle_fixed.md. Next
audit without this cutoff, then apply cycle budgets to profile 9.
Last confirmed remote f1e65fb.

OpenAI Codex. triangle_audit.py disabled the incidence cutoff
entirely. The exact replay visited 277818380 nodes and reproduced
all 99901 completions and 32 direct determinant tests. This
addresses the earlier cutoff defect independently of the revised
inequality. The conditional six-triangle conclusion stands.
Last confirmed remote 9055b7a.

OpenAI Codex. cell_min.py and cell_burn.py check profile 14
before pricing. The exact minimum over adaptive pivot choices
is 42181638271 outputs versus 42181655863 previously. Even
removing every duplicate under within-cell permutations leaves
41412618328 orbits. This approach alone saves less than 2%.
Informal coverage, exact Python. Next profile 9 and methods
using determinant restrictions during recursion. Remote 57c715d.

OpenAI Codex. Profile 9 passes the same exact cell optimization
and Burnside checks, with 38711039080 adaptive outputs and
38444872890 within-cell orbits. Optimizing the order saves only
5736 leaves. Next combine cycle counts and spectral tests for
five triangles at profile 9. Last confirmed remote b48aedc.

OpenAI Codex. Exact price_residues.py tests excluded every
square through 9.677 and 9.708 on profiles 9 and 14 respectively.
The terminal counts were unchanged despite additional Schur
decisions. These are conditional spectral bounds with informal
coverage. Next identify whole intervals of constant counts by
certifying a lower bound on every pruned subtree. Remote 55d5d7c.

OpenAI Codex. price_interval.py raises the strict spectral
bounds to 9.677015 and 9.708098 using the same terminal
nonsquare checks and new positive tests at 324 and 240
pruned nodes. Conditional on binary sign realization.
Next expand only those nodes failing at a larger endpoint.
Last confirmed remote 94146fe.

OpenAI Codex. price_reopen.py passed both exact screens.
The strict least eigenvalue floors for binary sign realizations
rise to 9.680 and 9.715 on profiles 9 and 14. Reopening only
the prior cutoffs gave 3723 and 3378 new complete leaves
respectively plus factored cubic tails. Conditional bounds,
informal coverage, no new Lean result. Next try a larger
jump or bound the newly opened subtrees by triangle counts.
Last confirmed remote ca4b3b3.

OpenAI Codex. price_reopen_high.py passed through 9.730
on profile 14, with 377 positive cutoffs and no surviving
square under the binary sign hypotheses. Exact Python and
C++ replay. Next accelerate continuation from the 377 nodes
and compare profile 9. Last confirmed remote e533dd5.

OpenAI Codex. The five price_reopen_nine.py levels passed
with no determinant square, extending the conditional strict
floor to 9.695 on profile 9. The 9.685 step reduced the live
cutoffs from 1175 to 328. Exact computation with informal
coverage. Next compare higher simultaneous thresholds.
Last confirmed remote 6867859.

OpenAI Codex. The larger profile 9 jumps in price_reopen_nine.py
reached 9.720 after 49643 additional complete leaves and the
separate cubic tails. Exact computation with informal coverage.
The conditional bounds now differ by .010. Next examine the
profile 9 tail growth above 9.720. Remote 683ffc4.

OpenAI Codex. triangle_rank.md separates the rank-one correction
before interpolation and sorts residuals across directed type
pairs. Exact Python passed all 20411 retained list records.
Under the record and sign hypotheses at least 651 profile 9
records require six triangles versus 178 by the old quotient
bound. On profile 14 this lighter test covers 3804 records,
short of the earlier 3871 by search. Informal proof. Next
optimize the residual trial under sorted pair prices. Last
confirmed remote 9c116f1.

OpenAI Codex. triangle_project.md projects the residual direction
off the type space and uses distinct neighbor lower costs for
each type pair. Exact Python passed all retained list records,
raising the conditional six-triangle count from 651 to 872 on
profile 9 and from 3804 to 3806 for the light profile 14 test.
No Lean claim. Next refine the four-cycle lower bounds using
actual candidate endpoint sets. Last Hadamard commit 058c7fb.

OpenAI Codex. triangle_wedge_set.py passed all 20411 records.
Counting unavoidable common neighbors over subsets of middle
types raises the profile 9 conditional six-triangle count from
872 to 1911 with the projected residual bound. No increase on
profile 14. Informal proof, exact Python. Next tighten the upper
spectral endpoint from the neighbor lists. Last Hadamard
publication 8b2a0e0.

OpenAI Codex. triangle_endpoint.md uses a list-specific
spectral bound. triangle_vertex.md prices the diagonal log
entries separately, allowing different Hermite contacts.
Exact Python checks on 20411 records raise the conditional
six-triangle count on profile 9 from 1911 to 3804 and 2846
respectively. On profile 14 the corresponding counts are
3851 and 3862, preserving the stronger earlier full search
result. Informal graph and analytic arguments, no Lean claim.
Next combine both tests at the list-specific endpoint.
Last confirmed campaign remote f1725b6.

OpenAI Codex. triangle_radau.md combines list endpoints and
vertex prices, then proposes double Hermite contacts from
weighted local moments. Exact Python checked all 20411 lists,
raising the conditional profile 9 six-triangle count to 4588
then 4970. Profile 14 reaches 3866 of 3871 by this test.
Informal analytic argument. Next constrain triangles by
available endpoint types at each vertex. Previous confirmed
campaign tip 27d372b.

OpenAI Codex. triangle_incidence.md charges the spare quartic
slope to repeated two-step endpoints separately inside and
outside the neighborhood. Exact Python gives 4976 conditional
six-triangle records in profile 9, 3866 in profile 14. Next
use type restrictions on the two-step endpoints. No Lean
promotion. Previous Hadamard publication 790998f.

OpenAI Codex. triangle_support.md excludes local triangle
positions without two distinct candidate endpoints, raising
the conditional profile 9 count from 4976 to 5462. Exact
Python checked 20411 records. The graph reasoning is informal.
Next constrain all pairs at a vertex by the same chosen
neighbors and count forced common neighbors by their types.
Previous Hadamard publication cfd43ef.

OpenAI Codex. triangle_local_graph.md requires one graph
on all selected neighbors and prices the remaining two-step
endpoints separately by type. Exact Python tested 20411
records with no empty local tables. The conditional profile
9 count reaches 6055, up 593. Profile 14 is unchanged.
Informal proof. Next constrain the residual stubs by the
available back edges at individual outside vertices.
Previous Hadamard publication a5a48d2.

OpenAI Codex. triangle_back.md charges each possible outside
target for its actual return stubs, maximizing the deficit
over sender subsets independently at three thresholds. Python
tested 20411 records and raises the conditional six-triangle
count to 6749 on profile 9. BackStubs.lean verified three
list lemmas. Next require integral global triangle and
four-cycle budgets across centers. Prior publication c5bbb24.

OpenAI Codex. triangle_residual.md obtains a positive cubic
walk penalty from the fifth divided difference. The exact
Python six-triangle test now covers 7193 profile 9 records
and all 3871 profile 14 records, giving another route to the
latter conditional result. Informal proof. Next price the
exact polynomial quotient on the entire spectral interval.
Previous publication b85f3d2.

OpenAI Codex. triangle_cubic.md checks the exact quotient
for each of 1560 contact triples on the full spectral
interval. Exact Python raises profile 9 from 7193 to 7978
and retains all of profile 14. Conditional comparison,
informal proof. Next use closed-walk counts at positive
four-cycle number as well. Prior publication 416e769.

OpenAI Codex. triangle_lift.md prices the exact incident
four-cycle loads for f≤2. The conditional six-triangle count
rises to 8091 on profile 9, retaining all 3871 on profile 14.
Exact Python checked both profiles. Informal proof. Next
constrain outside coordinates using their endpoint degrees
and the sum of three-step walks. Prior publication 8dd87f2.

## 2027-01-02 restoration

Restored the complete pre-deletion tree from commit 2bc081f0 (the union
of 3be17352 and 6966102a). The verified Hadamard revision 31 order-23
tree and its RESEARCH.md are back at their audited paths. Current
nine-vertex theta work is ported to
HadamardMaximalDeterminant/Auxiliary/Bounds, Inward23.lean,
.build/projects/HadamardMaximalDeterminant/tests and
RESEARCH_NINE_VERTEX.md. Its research note relies on the restored
RecordAttenuation.lean and GeneralParityEnergy.lean. The old verified
Hadamard source tree and manifest are unchanged.
