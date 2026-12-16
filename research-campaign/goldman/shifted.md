# A shifted logarithmic bound for arbitrary finite valence

**Informal analytic theorem.** Suppose the actual maximum valence
of a nonconstant analytic f on the disk is q≤p. Choose a value w
attained at q distinct points a₁,…,a_q. All are simple and there
are no further preimages by perturbation. Write

    f−w = c B exp(q L),   B=∏ (z−aᵢ)/(1−conj(aᵢ)z),   L(0)=0.

The constant c is nonzero. Put T=limsup |b_{q+j}|/binom(j+2q−1,2q−1).
If T>0, rotate the source so that for h=L+2 log(1−z),

    E=Σ n |hₙ|² < ∞.

For this rotation one has

    T ≤ |c| exp(−qE/2 − Σ Re L(aᵢ)).                          (1)

In particular T is finite. If q<p, then the normalized coefficients
at exponent 2p−1 tend to zero, giving eventual strict Goodman
because at least one of b₁,…,bₚ is nonzero. When q=p and the
vanishing order is smaller, (1) still needs comparison with

    Σ_{k=1}^p (k/p) binom(2p,p−k) |b_k|,

the limit of the Goodman right side after the same normalization.

## Boundary flux

Put b=log|B|, v=Re L, u=b+qv. For a piecewise smooth Jordan
domain Ω compactly inside the disk containing all the zeros,
with outward normal derivative ∂ν, we have

    ∮ u ∂νu ≤ 2π q max_{∂Ω} u.

Indeed on the image boundary for (f−w)/c this is the integral
of log|ζ| d arg ζ. Subtract the image curve from q copies of
a slightly larger circle. The resulting winding vanishes near
zero and is nonnegative everywhere off the curves. The exterior
derivative of this form is positive away from zero, so the claim
follows by Green's theorem and a limit of the larger radius.

Green's identities, using Δb=2πΣ δ_{aᵢ}, give the exact expansion

    ∮ u ∂νu = q² ∫Ω |L'|² + ∮ b ∂νb
                + 2q ∮ v ∂νb − 2πq Σ v(aᵢ).                (2)

First take Ω the concentric disk of radius s close to one.
On its boundary b=O(1−s) and ∂νb is uniformly bounded.
The boundary integral ∮ v ∂νb tends to 2πΣ v(aᵢ). To see this,
for s>|aᵢ| each factor contributes to s∂νb the series

    1 + Re Σ_{n≥1} (aᵢⁿ s^{-n} + aᵢⁿ sⁿ) exp(−inφ).

Multiplying by v and integrating gives
2π Re[(L(aᵢ)+L(s²aᵢ))/2]. Thus for some fixed C≥0,

    Σ n |lₙ|² s^{2n} ≤ 2 max_{|z|=s} v(z) + C               (3)

at all radii, enlarging C on the compact remaining range.

## Locating the possible growth direction

The derivation in dyadic.md now works with an additive C/2 on
the upper bound for v. For clarity, averaging (3) uniformly at
s=rˣ, ε≤x≤1, gives the same multiplier-one square completion
as tail.md plus C/2. After the same dominated limit the n=1
term is bounded near one. Thus max v=O(1+log(1/(1−r))).
Cauchy–Schwarz as in dyadic.md with the extra C in (3) justifies
the dyadic average. We obtain

    max v ≤ −2 log(1−r) + 2 log 2 + C/2 − min Dᵣ.

If no angle has finite D, compactness gives min Dᵣ→∞ and hence
max |f|=o((1−r)^{-2q}). This implies T=0 without any assumption
on the zeros. Indeed the circle mean J(r) of |f| satisfies

    r J'(r) = (1/2π) ∫_{|z|<r} |f'|²/|f| ≤ q max_{|z|=r}|f|.

The equality follows by Green's theorem off the zeros, whose
small inner circles contribute vanishing flux. The inequality
uses multiplicity q. Integrating gives J(r)=o((1−r)^{1−2q}),
and Cauchy at r=1−1/j proves the assertion. If T>0 the angle
therefore exists, giving finite E as in eventual.md.

## The sharp cut

Apply (2) on |z|<s=1−ητ with |1−z|>τ as in eventual.md,
now retaining the origin. The term ∮ b ∂νb tends to zero.
The integral ∮ v ∂νb still tends to 2πΣ v(aᵢ). Indeed both
changed arcs have length O(τ), ∇b is bounded there, and
|v|=O_η(1+|log τ|) on the arcs by the explicit logarithm
and the finite energy estimate for h. By the kernel and
cross-term calculations in eventual.md,

    ∫Ω |L'|² ≥ −4π log τ + 4π Re h(1−τ) + πE − O(η) + o(1).

Meanwhile b≤0 and the same bounded-v estimate of eventual.md
(with its distance variable |1−z|/τ) gives

    max_{∂Ω} u ≤ q [−2 log τ + Re h(1−τ) + o(1)].

Combining and taking the two limits gives
limsup Re h(1−τ)≤−E/2−Σ v(aᵢ)/q. Finally the dominated
Cauchy argument in eventual.md applies to the coefficient
of index N=q+j at τ=1/N, with the additional bounded factor
B tending to B(1) of modulus one in the rescaled integral.
The target shift contributes nothing for N>0, and
binom(N+2q−1,2q−1)/binom(j+2q−1,2q−1) tends to one.
This proves (1), including when q=1.

The proof uses no assumption about the initial vanishing order.
It has not been checked in Lean. The shifted bound is a growth
reduction, and does not assert the missing comparison for q=p.
