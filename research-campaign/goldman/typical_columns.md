# A first-row test, all quartics, and high-order zeros

**Informal theorem.** Let φ be normalized univalent on the disk
with real coefficients. Write f=c+φg where g satisfies the Goodman
inequalities at p−1. For p≥3 assume the first positive degree of
f−c is at least

    p−max(floor(11p/20), floor(p/2)+1).

Then f satisfies the Goodman inequalities at p. At p=4 this
allows every lower input. Together with typical_lift.md this
proves every Goodman row for every complex polynomial of degree
at most four in φ at parameter four. It also proves every row at
parameter p for P(φ) with deg P≤p and P−P(0) vanishing to at
least the indicated order. Indeed reducing the parameter by one
by removing φ and subtracting the constant preserves the required
order because the allowed column deficit is nondecreasing.

## Reducing each column to a single finite test

Use h, ψ, V, δ and the typical representation from typical_lift.md.
For i≥3 one has

    |ψᵢ| ≤ (i−1)V.

Here is a direct proof. On the space of square-integrable functions
of X let M denote multiplication by X and split off the constants.
The constant block is μ and the off-diagonal vector b=X−μ has
squared norm V. The compression T to the orthogonal complement
has norm at most two. By the block inverse formula for I−zM+z²I,

    ψ(z)=1−μz+z²−z² ⟨(I−zT+z²I)^{-1}b,b⟩.

The coefficients in the resolvent are Uₙ(T), whose norms are at
most n+1 by the spectral theorem and the explicit estimate of
typical_lift.md. Equivalently one can first approximate the law
by finite laws, use real symmetric matrix diagonalization and
pass coefficientwise by polynomial dependence on the moments.

Fix k with 2≤k≤p−1. For each a≥1 put

    dᵢ=D_{p−1}(a,k−i),  1≤i≤k,    d_{k+a}=1,
    A=d₁, B=d₂,   L=Σ_{i≥3}(i−1)dᵢ,

all unlisted dᵢ being zero. The sufficient test is

    L ≤ B+A/4                                             (1)

at **a=1 only**. It follows at every a. Indeed A/B increases
and each dᵢ/B for 3≤i≤k decreases as a increases, by the factor
(n²−l²) in the weight denominator at n=p−1+a and index
l=p−k+i−1. Finally (k+a−1)/B is nonincreasing since the product
for B contains a factor a when k>2 and a+1 when k=2, all its
remaining factors being positive and increasing. This product
comes from cancelling n±l in the consecutive factors from n−p+1
to n+p−1.

For 0≤V≤1 use δ≥V/4, |ψ₂|=1−V and the resolvent bound. Then

    Σ_{i≥1} dᵢ|ψᵢ| ≤ 2A+B.

For 1≤V≤2 we have δ≥1/4. The area argument in typical_lift.md
gives Σ_{i≥2}(i−1)|ψᵢ|²≤1. Cauchy–Schwarz bounds the sum from
i=2 onward by the square root of

    B² + Σ_{i≥3} dᵢ²/(i−1) ≤ B² + L²/8 ≤ (B+A/4)².

For the last step B≤2A by the decreasing weight per index.
For x=B/A∈[0,2], (x+1/4)²/8 ≤ x/2+1/16 by checking both
ends of the interval for a convex difference. This proves the
same bound for the full sum. Multiply by j−a+1 and sum over
1≤a≤j. The d_{k+a} terms pay exactly the complementary tail
in reciprocal_budget.md, proving the desired column inequality.
Column zero is automatic and column one uses the k=1 proof in
typical_lift.md, since the binomial multiplier there only grows
with p.

## A uniform range for the finite test

At a=1 put t=p−k. The weights at index l including the final
artificial endpoint l=p are

    (l/p) binom(2p,p−l).

For p≥160 in the stated range, t≥72 and k/(2p−k)≤r=11/29.
By successive binomial ratios,

    d_{2+s}/B ≤ (1+s/(t+1))rˢ       (1≤s≤k−1),
    A/B ≥ (t/(t+1))/r.

Therefore L/B≤(1−r)^{-2}−1+2r/[(t+1)(1−r)³].
This is less than 1+72/(73·4r), proving (1).

Run python3 -B research-campaign/goldman/typical_columns.py.
It checks the rational constant and all 6774 first-row tests at
3≤p<160, plus 4356 direct offset comparisons. No Lean claim.
At p=5 column k=4 the test fails; that failure concerns a sufficient
estimate only. The existence of such a factorization for arbitrary
p-valent input is not assumed.
