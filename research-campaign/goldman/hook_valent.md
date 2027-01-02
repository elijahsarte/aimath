# Exactly p-valent analytic perturbations meeting the numerator criterion

OpenAI Codex. Informal theorem with an exact degree certificate.
Fix p≥10 and an integer p/3≤k≤2p/3. Put s=p−k. Let

    g(z) = z/(1−z)² + ε z + Σ_{j≥2} δⱼ zʲ,
    0<ε≤1/8,    δⱼ≥0,    Σ j δⱼ ≤ ε/8.

Set L=1+17ε/4 and ρ=1/4+15ε/16. Take any complex a satisfying

    (9L/40)^s ≤ |a| < ρ^s.

This annulus is nonempty, by comparing its bases at ε=0,1/8.
Then f=g^p+a g^k is exactly p-valent on the unit disk and
satisfies **all Goodman inequalities strictly** by the criterion
in [hook_optimal.md](hook_optimal.md). These examples include
infinite analytic tails. The lower exponent can be a fixed
fraction of p and the relative phase of the two powers is free.

## Univalence and valence

For distinct disk points z,w put t=(1+z)/(1−z), u=(1+w)/(1−w).
Both lie in the right half-plane. Write M=(1+t)(1+u). The divided
difference of the first summand of g is (t+u)M/8. The perturbation
has divided difference ε+e with |e|≤ε/8 by the geometric sum.
If g(z)=g(w), then |M|≥1 implies |t+u|≤9ε≤3/2. Consequently

    Re M ≥ 1−(Im t + Im u)²/4 ≥ 7/16,
    |M|−Re M ≤ |t−conjugate(u)|²/2 ≤ |t+u|²/2 ≤ 9/8.

The second line uses twice the product of two absolute values
bounded by the sum of their squares. Hence |M|≤4 Re M. It follows
that Re((ε+e)/M)>0, contradicting t+u=−8(ε+e)/M. This proves
univalence of g.

For x+iy=1/(1−z), we have x>1/2 and hence

    |(x+iy)²+ε|²=(x²+ε)²+2(x²−ε)y²+y⁴≥(1/4+ε)².

Since Σ δⱼ≤ε/16 we get |g(z)|≥ρ |z|. By Rouché on circles of
radii tending to one, g covers the open disk of radius ρ. The
polynomial P(w)=w^p+a w^k has all p roots there counting
multiplicity. Its nonzero roots have modulus |a|^{1/s}. On a
slightly smaller circle still containing all the roots, Rouché
shows that small regular values of P have p distinct preimages
inside. Thus f=P∘g attains valence p and cannot exceed it.

## The numerator estimate

Choose V=(1−z)^{2p}. Then h=(1−z)²g has absolute coefficient
sum at most L. Indeed the perturbation contributes at most
4(ε+ε/16). By convolution, the absolute coefficient sum of

    Vf = h^p + a (1−z)^{2s} h^k

is at most L^p+|a|4^s L^k. The left side of (1) of hook_optimal.md
is therefore at most

    2p |a| (49/32)^k ((40/9)^s + 4^s).

For k≤i<p, Cᵢ=a[zⁱ]g^k. Positivity gives
|Cᵢ|≥|a| binom(i+k−1,i−k). It suffices to prove

    S = Σ_{i=k}^{p−1} (i+1) binom(2p,p−i) binom(i+k−1,i−k)
      > 2p (49/32)^k ((40/9)^s + 4^s).

For p=10,11,12 the script checks all twelve cases directly. For
larger p put n=2(p+k). In the sum replace i+1 by k+1 and replace
the last binomial by binom(2k,i−k), a lower bound by counting
subsets among multisets. Vandermonde gives

    S ≥ (k+1)(binom(n,s)−binom(2k,s))
      ≥ (k+1)p binom(n,s)/(p+k),

since the ratio of the smaller binomial to the larger is at
most 2k/n by the first factor in the product. Thus it suffices
that H(p,k)=binom(n,s)(32/49)^k(9/40)^s exceeds 16, using
4(p+k)/(k+1)≤16.

The ratio H(p,k+1)/H(p,k) equals

    (32/49)(40/9)(n+1)(n+2)s / ((b+1)(b+2)(b+3)),   b=p+3k.

It decreases in k since each of (n+i)/(b+i) for i=1,2
decreases, as does s/(b+3). Hence the minimum occurs at an
endpoint. For p=13,14,15 both endpoints exceed 16. As p
advances by three, the lower and upper endpoints advance by
j=1 and j=2 respectively. Write R(x,r)=(x+1)…(x+r).
At each endpoint the step ratio exceeds one by

    32^j 9^{3−j} R(n,6+2j)
      > 49^j 40^{3−j} R(s,3−j) R(b,3+3j).

Substitute p=p₀+3X, k=k₀+jX for the six starting endpoints.
Every difference has nonnegative coefficients with positive
constant, as verified over the integers.

Run python3 -B hook_valent.py for these six expansions, twelve
small cases, and 919 additional checks of ratios and convolution.
The analytic and general covering arguments are informal.
