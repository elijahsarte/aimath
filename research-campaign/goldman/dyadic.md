# Dyadic energy and a necessary condition for infinitely many violations

**Informal analytic results.** Let f be at most p-valent and analytic in
the disk with leading term zᵖ, p≥2. Put g=z exp L, gᵖ=f and
L=Σ lₙ zⁿ as in tail.md. Write aₙ=|lₙ|. For θ real set

    D(θ) = Σ [ n(aₙ−2/n)²/2 + aₙ−Re(lₙ exp(inθ)) ].

All summands are nonnegative. Put m=2p−1. Then

    limsup_{j→∞} |bₚ₊ⱼ| / binom(j+m,m)
      ≤ (p/m) (m! eᵐ/mᵐ) [4 exp(−min D)]ᵖ.

In particular infinitely many failures require some single angle θ
with D(θ)≤log 4 + log(p m! eᵐ/m^{m+1})/p. This condition uses all
logarithmic coefficients, allowing the first one to be large. For
instance if L has only even powers the missing odd terms force
D=∞, and the normalized coefficients tend to zero.

## Moment identity

For fixed 0<r<1 average the logarithmic energy inequality in tail.md
at Rₖ=r^{2^{−k}}, with weights 2^{−k}, k≥1. Write Mₙ for the
average of Rₖⁿ. Shifting the index gives exactly

    2M₂ₙ = rⁿ+Mₙ.

The average of Σ aₙ Rₖⁿ converges. Indeed the multiplier-one bound
(1) of tail.md applies with the n=1 term restored by square
completion, adding at most 8 for radii ≥1/2 since the second
moment in that uniform average is ≥r² and the numerator is ≤4. Hence U(s)=O(1+log(1/(1−s)))
as s tends to one. By Cauchy–Schwarz and energy at √s,

    Σ aₙ sⁿ ≤ √(2U(√s) log(1/(1−s))).

This is Oᵣ(1+k) at s=Rₖ since 1−Rₖ≥2^{−k}(1−r).
Thus the averaged quadratic and linear series converge.

Add the nonnegative averaged slack
Σ (Mₙ aₙ−n M₂ₙ aₙ²/2) to Re L(r exp(iθ)). The identity gives

    Re L(r exp(iθ)) ≤ 2Σ M₂ₙ/n − Dᵣ(θ),

where the first part of each D summand is weighted by M₂ₙ and
the second by rⁿ. By concavity, 1−r^h≥h(1−r) for 0<h≤1. Thus

    2Σ M₂ₙ/n = −2 Σₖ 2^{−k} log(1−r^{2^{1−k}})
               ≤ −2log(1−r) + 2log 2.

The minima of Dᵣ increase to min D, possibly infinite. Indeed use
compactness to extract a limiting minimizing angle as r increases
to one and pass to the limit first in any finite partial sum.
Consequently for any A>4 exp(−min D), M(s)=max |g| on radius s
is at most As/(1−s)² for s sufficiently close to one.

Integrate the F inequality of tail.md from that fixed starting
radius as there. The initial contribution vanishes after multiplying
by (1−r)ᵐ. At r=j/(j+m) this gives limsup of
|bₚ₊ⱼ| rʲ (1−r)ᵐ at most Aᵖ p/m. Divide by the corresponding
binomial expression, which tends to mᵐ exp(−m)/m!, and let A
decrease to conclude.

## Every bivalent row for a larger neighborhood

For p=2 suppose a₁≤1/30, equivalently |b₃|≤1/15. We show strict
Goodman inequalities for every j≥1. For j≤2 use near_gap.md
with the .36 bound of tenth.md. The same bivalent intervals as in
two_thirds.md pass with the new first coefficient through j=30.

For .5≤r≤.999 use the radial check in two_thirds.md, increasing
the upper bound on U by 2(1/30−.03). This gives
M(r)²/r≤.284(1−r)⁻⁴ by exp(x)≤1/(1−x) for 0≤x<1.
For r≥.999 use the first summand in Dᵣ alone. Since
exp(−t)≥1−t and −log r≤(1−r)/r,

    M₂ ≥ 1 − (2/3)(1−r)/r,
    M(r)²/r ≤ 16 exp(−M₂(2−1/30)²) (1−r)⁻⁴
             < .3354 (1−r)⁻⁴.

Apply the integrated bivalent comparison in two_thirds.md with
these constants and N=j+2, checking W at 33 and 2997. Run
python3 -B research-campaign/goldman/dyadic.py for the exact
scalar checks. No Lean proof of these arguments.
