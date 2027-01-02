# Quantitative localization with defect at most p^(1/1000)

OpenAI Codex. Informal refinement of star_power.md. Here the
exponent is specified in advance. This note covers localization
and phase control under the same analytic estimates, independently
of the final row argument. Constants C are independent of d,m,p.
Put H=1+d≤2p^.001, with d≥1. Use n=2p and normalize R=1.
By the explicit weights in star_defect.md,

    μᵢ/wᵢ = 1+O(H²/p),    ‖q‖ ≤ C H.

Consequently the inverse coefficient estimate through degree d
gives |Tₖ|≤C H d^k. It only needs s≤1+C H/p initially
and the absolute exponential coefficient bounds of star_outer.
On radius 1/(2d) the polynomial is bounded by C H.

## Large rows

For m≥p^.1 the effective length nv is at least c p^.1.
Apply the Poisson-minimum estimate and Jensen product bound of
star_power. Each actual root of modulus r costs at most

    exp(4r) min(1,2d/(nr)) (1+r/v).

For r≤p^(-1/2) this is ≤exp(4/√p)(1+2d/(nv)).
For r>p^(-1/2) it is ≤C H p^(-.1). Each missing factor
also costs ≤C H p^(-.1). Hence any subproduct is bounded by
exp(C(H/√p+H²/(nv)))=1+o(1) as an upper bound. Since the
prefactor is at most C H and |M|>1, there can be no missing
factor. Isolating one root gives

    1 ≤ C H (2d/(nr)+2d/(nv)),    nr ≤ C H².

Now the product before Jensen, including exp(4Σr), is bounded
by exp(C H³/(nv))=1+o(1). Therefore c≤|T₀|≤C H.

## Small rows

For m≤p^.1, J=m+d≤2p^.1 eventually. In the derivation of
star_power (2), the bound 4l J^l gives an error C J²/p
after summing the nonlinear directions, since s^J≤2.
The pure linear factor C_m/m! differs from one by O(J²/p).
Thus failure forces |1−s|≤C H p^(-.8), and
1−|Z|≤C H p^(-.7) by comparing each s^(m+i) with one.
The inverse coefficient at index zero satisfies

    T₀ = Σ(−1)^i qᵢ/i! + O(H³ p^(-.8)),

using the degree-d exponential estimate and d|1−s|.
Projection on the ray of Z loses at most C H(1−|Z|).
As the unweighted sum of moduli in this norm is ≥1−o(1),
|T₀|≥1−o(1). At radius c/H² the sum of nonconstant terms
is bounded by C H dc/H² divided by 1−dc/H², below 1/2
for small absolute c. Thus all scaled root moduli are ≤C H²
also in these rows.

## After renormalizing the constant

Use the symmetric Laurent normalization of star_power. Then
c/H≤R≤C, ‖q‖≤C H and t₀=1+O(H⁶/p²) by the product.
The change in slope modulus is O(H³/p²). Factorial inversion
still gives |tₖ|≤C H d^k. On each fixed annulus B−1 costs
O(H²/p), its imaginary coefficient part O(H Y/p), also with
fixed derivatives by geometric summation. Take θ=C H Y/p
in the energy estimates.

Write F=√Δ+H²√E/p. With φ=arg Z, weighted Cauchy gives
‖Im(exp(−iφ)q)‖≤C H√Δ. The imaginary inverse coefficients
after factorial normalization cost C H²√E/p through d by
the series norm of the imaginary exponent starting in degree
two. Inverting the rotated vector now gives

    |Im(exp(−iφ)tₖ)| ≤ C H F d^k.

Use the real t₀≥1 to obtain |sin φ|≤C H F, and undo the
rotation to get Y+‖Im q‖≤C H² F. In particular

    Y²+‖Im q‖² ≤ C H⁸(Δ+η/p²),    θ² ≤ C H¹⁰(Δ+η/p²)/p².

No d-dependent constants in the analytic energy or angular
comparison are asserted here beyond the uniform hypotheses of
star_one and star_power. These estimates give explicit budgets
for verifying the terminal absorption steps.
