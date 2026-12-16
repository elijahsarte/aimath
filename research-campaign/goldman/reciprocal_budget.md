# Lifting through a general analytic factor

**Informal theorem.** Let φ(z)=z h(z) be analytic on the unit disk,
h₀=1, and let ψ=1/h as a series at zero. Assume

    |hⱼ|≤j+1,             Σ_{i≥1} i|ψᵢ| ≤ 4.

If g satisfies every Goodman row at p−1, then f=c+φg satisfies
every row at p, p≥2. In particular every linear combination of
1, φ₁, φ₁φ₂,…, φ₁⋯φₚ satisfies all rows when each factor obeys
these two estimates. Arbitrary normalizations of the factors by
nonzero constants do not affect the conclusion for the span.

The h bound is automatic for normalized univalent φ by the
Bieberbach theorem. For example, every normalized univalent φ with
Σ_{i≥2}(i−1)|ψᵢ|≤1 qualifies since i≤2(i−1) for i≥2.
Quadratic denominators from lifting.md also qualify directly.
This extension imposes no common denominator, rationality or
valence hypothesis. The factorization is an additional condition.

## A coefficient budget

Let Dₚ(j,k) be the multiplier at p+j for index p−k, zero when
k<0 or k≥p. Fix 0≤k<p and j≥1. For i≥0 define

    Cᵢ=Σ_{a=1}^j (j−a+1) D_{p−1}(a,k−i)       if i≤k,
    Cᵢ=max(0,j+k−i+1)                         if i>k.

Writing bₙ for the positive coefficients of f, those of g satisfy
gₙ=Σ_{i=0}^n ψᵢ b_{n+1−i}. Expand bₚ₊ⱼ as the convolution of
h and g at p+j−1. For g indices ≥p apply the lower Goodman
inequality, substitute the expansion of each g index ≤p−1 and
take absolute values. The cost of |b_{p−k}| from this part is
at most Σ_{i≤k} Cᵢ|ψᵢ|. For g indices <p the actual multiplier is

    Σ_{i=0}^k h_{j+k−i} ψᵢ = −Σ_{i=k+1}^{j+k} h_{j+k−i} ψᵢ

by hψ=1. When k=0 bound it by j+1 directly. The total then fits
Dₚ(j,0) by lifting.md. Otherwise use the right side and pay at
most Σ_{i>k} Cᵢ|ψᵢ|. The exact identity in lifting.md gives

    Dₚ(j,k)=C₀+2C₁+C₂     (k≥1).

We claim C₂≤2C₁ and 2Cᵢ≤iC₂ for all i≥2. For k=1 use C₂=j
and C₁≥j from the initial summand. For k≥2 put t=p−k≥1.
The weights in C₁,C₂,…,Cₖ are respectively for lower indices
t,t+1,…,t+k−1. At fixed lower parameter q=p−1 and row n=q+a
the weight divided by the index l decreases as l increases.
Indeed the consecutive ratio is

    (q−l)(n²−l²) / [(q+l+1)(n²−(l+1)²)] < 1

since denominator minus numerator is
(2l+1)(n²−l²−q−l−1).
Thus C₂/C₁≤(t+1)/t and Cᵢ/C₂≤(t+i−1)/(t+1)≤i/2
for 2≤i≤k. Terms with i>k satisfy Cᵢ≤j≤C₂ since the
first-offset multiplier is at least one. This last fact follows
from its factorial formula at n=q+1 or from lifting.md.

Finally x=|ψ₁|=|h₁|≤2. Thus

    Σ_{i≥1} Cᵢ |ψᵢ| ≤ C₁x+C₂(4−x)/2 ≤ 2C₁+C₂.

This proves the theorem. The iteration starts at parameter one by
the h estimate. For a direct nonrational example let ψ=exp(z)−z.
The absolute tail sum for i≥2 is e−2<1, so h is analytic and its
coefficients have modulus at most one by convolution induction.
The derivative budget is e−1<4. The script reciprocal_budget.py
checks 145200 weight comparisons and 900 entries obtained by exact
triangular inversion for this example. No Lean claim. The criterion
does not imply every p-valent function admits such a descent.
