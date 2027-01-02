# A coefficient kernel and a fixed root radius in arbitrary high valence

**Informal theorem with exact scalar checks.** Let p≥20. Suppose f is
analytic and at most p-valent in the disk and f(0) has p preimages
counting multiplicities in |z|≤1/100. In the normalization of cluster.md
at w=f(0), suppose |L'(0)|≤1/10. Then every Goodman row holds strictly.
There is no dependence of the radius on p. We use all first p coefficients.

## A general kernel criterion

Normalize g=(f−f(0))/c as in cluster.md. For P=∏(z−aᵢ) write

    g=P A,   A=exp(pL)/∏(1−conj(aᵢ)z),   B=1/A.

Here B denotes the inverse of A, not the Blaschke product in cluster.md.
Write dₙ, Aₙ, Bₙ for coefficients. Since P has degree p and d₀=0,
substituting the coefficients of P=gB into g=PA gives

    dₚ₊ⱼ = Σ_{k=0}^{p−1} d_{p−k} H(j,k),
    H(j,k) = Σ_{i=0}^k Bᵢ A_{j+k−i} = −Σ_{i=k+1}^{k+j} Bᵢ A_{j+k−i}.

The last identity uses AB=1 and j≥1. For any radii x,y in (0,1)
and circle maxima M_A,M_B,

    |H(j,k)| ≤ x^{-j} y^{-k} M_A(x) M_B(y).                  (1)

Indeed after multiplying by xʲ yᵏ, the weights on
(Bᵢ yⁱ)(A_{j+k−i} x^{j+k−i}) are (x/y)^{i−k}. Use the first
sum for y≤x and the second for y>x. All weights are ≤1, so
Cauchy–Schwarz and Parseval give (1). For k=0 take y=0 with
negative-side factor one. For y<x the first sum and Cauchy's
coefficient estimate also give

    |H(j,k)| ≤ x^{-j} y^{-k} J_A(x) M_B(y)/(1−y/x),           (2)

where J_A is the circle mean of |A|. These identities and estimates
hold for any polynomial factorization with an invertible A.

Put Dⱼ=binom(2p+j−1,j), α=.77. The Goodman multiplier at p−k
is exactly

    Dⱼ binom(2p,k) [(p−k)/p] [j/(j+k)] [(2p+j)/(2p+j−k)].

Thus it suffices to find radii with

    x^{-j} M_A(x) < α Dⱼ,                                       (3)
    α y^{-k} M_B(y) (k+1)p/(p−k) < binom(2p,k),                (4)

allowing J_A(x)/(1−y/x) instead of M_A(x) when y<x. Indeed
j/(j+k)≥1/(k+1) and some d₁,…,dₚ is nonzero by valence.

## The two growth factors

Set s=.01, K=1+4s. The weighted area estimate (1) of cluster.md
remains valid because (1+s)/(1−s)<K. At radius R with its parameters
λ,D,E we therefore have

    M_A(R) ≤ [ E^K/(1−sR) ]ᵖ,
    M_B(R) ≤ [ (1+D)^{2K/λ} (1+sR) ]ᵖ.

For λ=2 and R≤1/4 use D≤.36R, since 1/√15<.26.
The respective bounds are exp(.43pR) and exp(.385pR) by
−log(1−u)≤u/(1−u) and log(1+u)≤u. For λ=2 and R=.5
use D≤.34 to get M_A≤1.56ᵖ and M_B≤1.37ᵖ.

## Positive offsets through 30p

For 1≤j≤p/4 use x=j/p. Since Dⱼ≥(2p)ʲ/j!, the ratio
on the left of (3) to Dⱼ is at most (exp(.43)/2)ʲ j!/jʲ<α.
For floor(p/4)≤j≤p take x=.5. The endpoints of
1.56ᵖ·2ʲ<α Dⱼ pass for 20≤p≤39. The log concavity and
addition argument of cones.md extends these to all p≥20.
In this range with a floor, split off 20 repeatedly, so that
the lower endpoints still add exactly.

For p≤j≤30p use the three cones in tenth.md. Their E values
are below 2¹⁰. Hence E^{K−1}/(1−sR)≤exp(.4)/.99<1.53.
Check (3) using (1.53 E)ᵖ at the endpoints for 20≤p≤39
and lift by the same argument. The factor α persists since
α²≤α.

## The inverse factor

For 1≤k≤p/4 use y=k/p. At k=1, y≤1/20 gives D≤.151y
and M_B(y)≤exp(.151K+s)<1.2. Thus (4) follows from
α·.6·2·20/19<1. For k≥2, binom(2p,k)≥(7p/4)ᵏ/k!
and exp(.385)<1.47. Therefore

    y^{-k} M_B(y) / binom(2p,k) ≤ .84ᵏ k!/kᵏ ≤ .84ᵏ 2^{1−k}.

Use p/(p−k)≤10/9 at k=2 and ≤4/3 for k≥3. The required
comparisons hold at k=2 and 3, and (k+1)·.84ᵏ·2^{1−k}
decreases thereafter.

For floor(p/4)≤k≤p−1 take y=.5. Define

    V(p,k)=1.37ᵖ·2ᵏ (k+1)p / [(p−k) binom(2p,k)].

The successive ratios 2(k+2)(p−k)/[(2p−k)(p−k−1)]
increase, so check αV<1 at the endpoints. Both pass for
20≤p≤23. At k=p−1, increasing p by one multiplies the
numerator after removing p−k by at most 2·1.37·(21/20)²,
while the binomial ratio (2p+2)(2p+1)/(p(p+2)) exceeds 7/2.
At k=floor(p/4) increase p by four and k by one. The ratio
of numerators including the factor 1/(p−k) is bounded by
2·1.37⁴·(6/5)·(5/4). The binomial ratio is at least

    [(2p+8)/(k+1)] (1+7/(2p))ᵏ ≥ 8·1.7,

since k≥p/5. This proves (4) uniformly.

## Positive offsets after 30p

Use x=j/(j+2p−1)≥15/16. All y above are ≤.5, so (2) costs
a factor below 3. The additive energy proof of cluster.md
through (2) there applies at s=.01. Its requirements are
2/(1−2s)<3, 6(1+6s)<7 and K(.1+2s)/(1−s)<1.
Consequently the integrated circle mean bound of tenth.md
applies to g with the factor exp(20ps) retained. To spell
out the resulting inequality, put m=2p−1 and

    C=81(1/16)⁷+(4/7)(16/15).

Use .662 for the larger of the two effective constants in
tenth.md. Since J_g(x)≤exp(20ps) xᵖ .662ᵖ C (1−x)^{-m}
and |P|≥(x−s)ᵖ on the circle, we obtain

    x^{-j} J_A(x)/Dⱼ ≤ C e √m [.662 exp(22s)]ᵖ,

using x/(x−s)≤exp(2s) and Dⱼ xʲ(1−x)ᵐ≥1/(e√m) from
tail.md. Three times this expression is below α already at
p=20, even replacing m by 2p, and decreases thereafter.
This finishes the theorem.

Run python3 -B research-campaign/goldman/kernel.py for the
rational checks including 160 positive endpoints, inverse
comparisons, the integral and 567 prior radial cells. The proof
is informal. Unlike cluster.md this argument uses w=f(0).
The fixed radius and logarithmic derivative restrictions remain.
