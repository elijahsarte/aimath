# Localizing failures throughout the square-root defect range

OpenAI Codex. Informal conditional reduction for sequences with
p→∞ and 1≤d=o(√p). Continue to assume the Blaschke star estimate
of star_outer.md including its Poisson refinement in star_power.md.
Write n=2p, J=m+d, and use the notation qᵢ, M, R, Z, μᵢ, wᵢ, v
of star_defect.md and star_power.md. Suppose |M|>R. Scale to

    ‖q‖=Σ |qᵢ|/i! = 1

before localization. This is possible since the order p−d is
exact. The weight formula gives μᵢ/wᵢ=1+O((i+1)²/p), hence
c m/J≤R≤C. Use the Blaschke representation and polynomial T of
star_power.md, rotating to make the analytic slope s nonnegative.
Its exponent A has s≤1+C d/p and |Aₗ|≤C₀^l n^(1−l) for l≥2.
The slope bound is from star_outer. For the higher coefficients
the same comparison on radius 1/2 bounds the outer real part
above by Cp with zero mean, so the Fourier coefficients cost
Cp there. The d logarithms of the denominator obey the same
bounds. Since d²/p=o(1), the coefficient estimates through d
and triangular inversion give

    |Tₖ|≤2 d^k,      max_{|u|≤1/(2d)} |T(u)|≤4.                 (1)

We prove there are no missing roots, each scaled displacement
n|αⱼ|≤C d and |T₀|≥c. Pass to subsequences on which m/d is
bounded or tends to infinity.

## Rows with m/d bounded

In fact the following argument works whenever J=o(√p).
Refine the derivative identity (1) of star_power.md to

    i! |∂ₗ Cᵢ| ≤ 4 l m (m+i)^(l−1),     l≥1.                  (2)

Indeed each nonzero summand is bounded by four times

    [i!/(i−r)!] [m!/(m−l+r)!].

The second falling factorial includes m since r≤l−1. The
remaining l−1 factors cost at most m+i each. The estimates
|aⱼ|,|b′ⱼ|≤2/j! hold through J by the absolute series norm
at J, since dJ/p+J²/p=o(1). Integrate (2) from su to A
along the straight segment. The pure value, including its
normalization n^m/(Nₘ m!)=1+O(m²/p), now gives

    |Cᵢ(A)−(−1)^i μᵢ s^(m+i)| ≤ C m(m+i)/(p i!).

Summing against q costs only C m J/p. If s≤1 then failure
therefore implies

    c m min(1−s,1/J)
      ≤ Σ μᵢ |qᵢ| (1−s^(m+i)) ≤ C m J/p.

Use 1−s^k≥(1−exp(−1)) min(k(1−s),1) and ‖q‖=1.
Since J²/p→0 this forces 1−s≤C J/p. For s>1 the absolute
slope difference is already O(d/p). Thus |1−s|≤C J/p and
|M−Z|≤C m J/p. In particular Δ=R−|Z|≤C m J/p.

Project Σ (−1)^i qᵢ/i! onto the ray of Z. The loss from
its unit sum of absolute values is ≤C(J/m)Δ=O(J²/p).
By inversion T₀ differs from that signed sum by O(J²/p),
since the factorial-normalized inverse exponential differs
from exp(−u) through d by O(d|1−s|+d²/p). Thus |T₀|=1+o(1).
Together with (1) this excludes zeros of T on |u|≤c/d.

## Rows with m/d tending to infinity

Here nv/d→∞ and R=1+o(1). A product estimate costing
exp(C d²/(nv)) can be too large. Instead, choose an absolute
constant K≥8 and divide T by u^h for its h missing factors
and by (1−nαⱼ u) for just the roots with n rⱼ>Kd, rⱼ=|αⱼ|.
Call these roots large. On |u|=1/(2d) each removed linear
factor has modulus at least n rⱼ/(4d). By (1) and the maximum
principle the remaining polynomial has supremum at most

    4 (2d)^h ∏large 4d/(n rⱼ)

on that whole disk, including |u|=1/(nv). For the retained
roots Σsmall rⱼ≤K d²/n=o(1), hence their denominator factors
∏small |1−conj(αⱼ) z|^(−1) cost 1+o(1) uniformly on |z|=v.

Apply the outer absolute integral estimate as in star_power.md
with Poisson deficit h+Σ 2rⱼ/(1+rⱼ). On the saddle circle
bound each removed factor together with its denominator by

    |1−αⱼ/z| / |1−conj(αⱼ) z| ≤ 1+rⱼ/v.

Thus

    |M| ≤ (16+o(1)) (2 exp(2) d/(nv))^h
           ∏large 4 exp(4) (d/(n rⱼ)+d/(nv)).

All factors are below 1/40 eventually if K is chosen first
sufficiently large. Failure is impossible unless h=0 and no
large root exists. Now |T(u)−T₀|≤C d/(nv)=o(1) there by (1).
A second application of the outer bound gives
|M|≤(4+o(1))(|T₀|+o(1)), so |T₀|≥c as required.

## Symmetric normalization and phase

Move to F=z^p B g^(−n) as in star_uniform_energy.md, normalized
by g(0)=1, g′(0)=−s≤0. This divides the coefficient magnitudes
by |T₀|, and changes the slope modulus by O(d²/p²) because
Σrⱼ≤C d²/p. Thus ‖q‖ is bounded above and below, R≥c m/J.
Write tₖ=n^k B₋ₖ and Y=max |Im tₖ|/d^k for 0≤k≤d. Inversion
gives |tₖ|≤C d^k, and t₀=1+O(d⁴/p²)≥1 by the constant term
of the product. Consequently star_uniform_energy applies with
κ=C d/p + C d⁴/p²=o(1) and θ=C d Y/p. The estimate for the
constant term of B can also be reduced by the zero constant
of log B. Specifically |B−t₀|≤C d/p on the circle, hence
averaging log B gives log t₀=O(d²/p²) by Taylor expansion.
One can therefore use κ=C d/p throughout.
The initial bounds of star_uniform_energy use Σrⱼ=o(1),
which now follows from Σrⱼ=O(d²/p). Its geometric summations
use the improved |tₖ|≤C d^k here, independently of the earlier
1/1000 exponent.

Let φ=arg Z (zero if undefined) in this normalization. With
Δ=R−|Z| and E as in star_uniform_energy, put

    L=√(JΔ/m) + (d²/p) √E.
    Y+‖Im q‖+|sin φ| ≤ C L.                                    (3)

Indeed weighted Cauchy gives ‖Im(exp(−iφ)q)‖≤C√(JΔ/m).
The imaginary part of the inverse exponential has factorial
bound C(d²/p)√E through d by the local coefficient estimates,
since the imaginary exponent starts at degree two. Thus
|Im(exp(−iφ)tₖ)|≤C d^k L by inversion. Use t₀≥1 for sin φ
and undo the rotation. The preliminary inversion used only the
absolute coefficient bound from the first normalization and
the small logarithmic change in passing to the symmetric one.

For J=o(√p), redo the first row argument with the symmetric
exponent. Positive Laurent modes add at most C md/n² to M
by summing (md/n²)^k using |tₖ|≤C d^k. The leading scale
‖q‖ is now comparable to one. This gives Δ≤C m J/p again
and cos φ=1−o(1) by the same signed projection, since the
coefficient of degree zero in the inverse expression is t₀
real positive. This reapplication avoids assuming that the
input rotation fixing the new slope preserves the signed sum.

This is a localization and phase argument. Terminal comparison
requires the separate row estimates. The exact combinatorial
and scalar tests in star_sqrt.py do not certify the analytic
implications.
