# Every Goodman row for a cluster of arbitrary roots

**Informal theorem with exact scalar checks.** Let p≥2 and f be
analytic and at most p-valent in the disk. Suppose for some w the
preimages of w include p points counted with multiplicity inside
|z|≤s=10⁻⁶/p². Write

    (f−w)/c = B exp(pL),    B=∏ᵢ (z−aᵢ)/(1−conj(aᵢ)z),    L(0)=0.

There are no further preimages, by perturbation, so this normalization
exists with c≠0. Suppose |L'(0)|≤δ, where δ=.01 for p=2 and δ=.10
for p≥3. Then for j≥1,

    |bₚ₊ⱼ| < .999 |c| binom(j+2p−1,j) < |bₚ| binom(j+2p−1,j).

In particular the full Goodman bounds hold strictly. This allows
p distinct roots and makes no hypothesis on the ramification of
any point. An additive constant does not affect the coefficients
in the theorem. Work below with g=(f−w)/c, writing dₙ for its
coefficients and lₙ for those of L.

## Weighted area after removing the roots

Put K=1+4s. For 0<λ≤2 define H=exp(−λL/(2K)). Then

    Σ (2n−λ)|Hₙ|² ≤ λ,     n≥1.                            (1)

To see this, take a radius ρ close to one, factor
g(ρz)=ρᵖ B_ρ(z) exp(pL_ρ(z)) with B_ρ the Blaschke product
for aᵢ/ρ and

    L_ρ(z)=L(ρz)+p⁻¹ Σ log[(1−conj(aᵢ)z/ρ)/(1−conj(aᵢ)ρz)].

On the unit circle the angular derivative of arg B_ρ is a sum
of p Poisson kernels, at most p(1+s/ρ)/(1−s/ρ)≤pK for ρ
sufficiently close to one. The winding integral of gap.md applied
with weight |g|^{−λ/(Kp)} is nonnegative. Substituting the preceding
factorization, dropping the positive constant, and using the
Poisson bound gives

    0 ≤ ∫ |H_ρ|² [pK − (2Kp/λ) Re(z H_ρ'/H_ρ)] dθ,

where H_ρ=exp(−λ L_ρ/(2K)). Orthogonality yields (1) for H_ρ.
Pass first in finite partial sums by local convergence, then
increase the cutoff since the weights are nonnegative.

Consequently at radius R we have, as in near_gap.md,

    |H−1| ≤ λδR/2 + (Σ_{n≥2} λ R^{2n}/(2n−λ))^{1/2} = D,
    |exp(pL)| ≤ E^{Kp},     E=(1−D)^{−2/λ}   if D<1.

In particular with λ=2, R≤.5, D≤.68R. At R=s we also have
D≤(.1+2s)s, so |Re L|≤K D/(1−D)≤s throughout |z|≤s.

## Early coefficients

Let ε=10⁻⁶. On R≥1/p, the series for log(1−z) gives
|log(B/zᵖ)|≤3ps/R≤3ε, using the branch obtained by summing
the numerator and denominator logarithms. At R=1/p the previous
λ=2 estimate gives |exp(pL)|≤exp(2)<8. Thus g differs from
zᵖ exp(pL) on that circle by at most

    Rᵖ · 8 [exp(3ε)−1] < .001 Rᵖ.

Cauchy gives |dₚ|>.999 and |dₚ₊₁|≤p(δ+.001), as needed.

For offsets 2≤j≤30p when p≥3 and 2≤j≤30 when p=2, take
the radii and parameters of short_fix.md, tenth.md and the
bivalent intervals of two_thirds.md with δ=.01 for p=2.
All radii are ≥1/p. Their scalar comparisons give

    R^{-j} Eᵖ < .99 binom(j+2p−1,j),     log E ≤ 10.

For j≤p use the short_fix.md estimates with the .99 margin,
including 4/.66²<.99·10, and E≤1/.66. For the remaining
ranges the script checks the bivalent rows and the 18 cone
endpoints, using the same log-concavity and addition proof as
displacement_all.md. The finite list of E values is below 2¹⁰.
The Cauchy comparison for g costs an extra factor at most
exp(3ε+4sp log E)≤exp(43ε), preserving the .999 bound.

## An additive error for logarithmic energy

Use the exact boundary identity (2) of shifted.md on the circle
of radius R≥.5. Write b=log|B|, v=Re L and U(R)=max v there.
Everywhere on the circle

    |b/p−log R|≤6s,    |R ∂ν b/p−1|≤6s.

Indeed each logarithmic or derivative error is bounded by
2(s/R)/(1−s/R) per factor. The mean of R ∂ν b/p is one.
Consequently the normalized flux ∮ b ∂νb/(2πp²) differs from
log R by at most 7s. Also ∮ v ∂νb=π Σ [v(aᵢ)+v(R²aᵢ)]
as in shifted.md. Thus the flux inequality gives

    (1/2) Σ n|lₙ|² R^{2n}
       ≤ U(R) + 6s + 7s − p⁻¹ Σ v(R² aᵢ)
       ≤ U(R) + 14s.                                          (2)

The error is additive, independent of the size of U. This is
needed to preserve the coefficient exponent in the tail.

## Late coefficients

The two_thirds.md averages for R≥.5 use only radii ≥R and
multipliers β≤1. Thus (2) adds at most 14s to the same upper
bounds for U, including the large-radius estimate of tenth.md
where the quadratic first term is retained. The Blaschke bound
adds another 6s to log(max |g|)/p compared with log R+U.
In other words all earlier upper bounds on the pth power of
the radial maximum of the normalized root can be used for
max |g| after multiplication by exp(20ps). For p=2 the .03
estimates of two_thirds.md suffice as δ=.01.

The circle mean J of |g| satisfies R J'(R)≤p max |g| by the
area formula of shifted.md. The initial bound J(.5)≤max |g|
on that circle and every term of the integrated inequality thus
cost the same factor exp(20ps). For p≥3 use the tail comparison
of tenth.md with the .997 margin checked in displacement_all.py.
For p=2 use the W comparisons at N=33 and 2997 of two_thirds.md,
also with margin .997. Since .997 exp(20ps)<.999, Cauchy applied
to J proves the remaining rows.

Run python3 -B research-campaign/goldman/cluster.py. It verifies
the stated scalar margins, the prior derivative and integral and
567 radial cells. The analytic proof is informal. The cluster and
small logarithmic derivative assumptions are substantial restrictions.
