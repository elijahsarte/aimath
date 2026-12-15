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
