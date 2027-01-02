# A bivalent sextic obstruction from the minimum modulus

**Informal proof, exact Python checks.** Consider

    P(z) = z(z-u) ∏_{i=1}⁴ (1+a_i z)

with 0 < r = |u| < 1 and |a_i| ≤ 1. Suppose P is at most bivalent on the open unit disk. If the four a_i lie on one real line through zero, the third and fourth Goodman rows hold. Together with the repository's bivalent_sextic_goodman_from_five this gives all rows for this sextic family. Complex u is allowed. Rotation and nonzero scalar multiplication preserve the inequalities and valence, so assume the a_i are real with S = Σ a_i ≥ 0.

The earlier two-target calculation specializes at p=2 to a unique later law. For t = |1-uS| the third majorant B = 5r+4t has mean μ = (5r+16t)/B on nodes 1,4, and the fourth majorant is exactly (103-7μ)B/30 = 16r+10t. This alone gives no phase information. The useful extra constraint comes from the same four factors controlling the modulus at the opposite boundary point.

## Saturation test, valid even for complex factors

For any r < R < 1 and |ζ|=1, bivalence requires

    |P(ζ)| ≥ R(R-r) ∏ (1-R|a_i|).

Otherwise a point just inside ζ has image below this lower bound for |P| on the circle of radius R. Its image has an open neighborhood covered by points outside that circle and inside the disk by the open mapping theorem. Choose a noncritical value there still below the lower bound, possible since a nonconstant polynomial has finitely many critical values. Rouché gives two preimages inside the circle counted with multiplicity, hence two distinct ones as well as the outer preimage. This contradicts bivalence.

## Row restrictions

Let E = Σ_{i<j} a_i a_j, T = Σ a_i². Then 2E = S²-T and E ≤ 3S²/8 by Cauchy. A fourth violation forces

    12r+10t < |E|

since the third elementary symmetric sum has modulus at most 4. For S ≤ 27/10, |E| ≤ max(2,3S²/8) and 10(r+t) ≥ 10/max(1,S), impossible. Thus S > 27/10 and E > 0. Also r < 2/5 since otherwise

    3S²/8 ≥ E > 10((S+1)r-1) ≥ 10((S+1)·2/5-1),

impossible by convexity and the endpoint checks 27/10 and 4.

A third violation forces |S-uE| > 5r+4t. If E ≤ 0, then S ≤ 2 and |E| ≤ 2-S²/2. Consequently S²+|E| ≤ 4 and S ≤ S²r+St, a contradiction by the triangle inequality. Otherwise S > 0. Splitting S-uE = S-E/S + (E/S)(1-uS) gives

    5r + (4-E/S)t < S-E/S = (S²+T)/(2S).

Here 4-E/S ≥ 5/2. For S ≤ 2 this contradicts S ≤ S²r+St. For S > 2 the left side is at least 5/S, so S²+T > 10 and S > √6. Substituting t ≥ Sr-1 yields

    (5+5S/2)r < (S²+T)/(2S)+5/2.

With T ≤ 4 this implies r < 1/√6 < 41/100. Indeed equality of the two comparison sides holds at S = √6, r = 1/√6, T = 4, and the left slope then exceeds 1/2 while the right slope is at most 1/2. When all a_i ≥ 0, T ≤ S so S > 27/10 and the same inequality gives r < 2/5.

## Closing both rows

Take R = 13/20 and ζ = -1. For nonnegative factors put f(x) = (1-x)/(1-Rx). This is decreasing and concave on [0,1]. If all a_i ≥ 0, arithmetic-geometric mean and Jensen give

    ∏ (1-a_i)/(1-R|a_i|) ≤ f(27/40)^4 < R(R-2/5)/(1+2/5).

Otherwise S > 12/5 permits exactly one negative factor. The other three have mean greater than 4/5. The negative factor contributes at most 2/(1-R), so this argument alone does **not** give the smaller constant 2/(1+R) one would obtain from an incorrect sign in the denominator. Instead write the negative factor as -x. Then 0 < x < 3-√6 < 3/5. The product is bounded by

    (1+x)/(1-Rx) · f((12/5+x)/3)^3.

This decreases with x. The positive logarithmic derivative from the first factor is 1/(1+x)+R/(1-Rx) ≤ 1+R/(1-3R/5), while the magnitude from the remaining factors is at least (1-R)/((1-4/5)(1-4R/5)), which is larger. Thus the product is at most f(4/5)^3 < R(R-41/100)/(1+41/100).

In either case |P(-1)| ≤ (1+r)∏(1-a_i) contradicts the saturation test. This proves the claimed family result. The genuinely noncollinear complex case remains open.

The standalone script `python3 -X utf8 research-campaign/goldman/line.py` checks scalar rational constants and a regression grid of sorted signed eighths with S ≥ 0 and radii 1/20 through 19/20. It bounds the phase by t ≥ |1-Sr|. Neither these checks nor this written proof constitute Lean verification.
