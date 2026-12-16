# Eventual Goodman for every fixed function with a saturated zero

**Informal analytic theorem.** Let p≥2 and let f be analytic and at
most p-valent on the open unit disk, with initial term zᵖ. Then
either f=zᵖ/(1−ωz)^{2p} for some |ω|=1, or

    limsup |bₚ₊ⱼ| / binom(j+2p−1,2p−1) < 1.

Consequently each fixed function in the second case satisfies all
sufficiently late Goodman inequalities strictly. This gives no
uniform starting index. It does not address zeros of lower order.

## Reduction to finite Dirichlet energy

If the coefficient limsup is zero we are done. Otherwise dyadic.md
gives an angle with finite D. Rotate the source and renormalize so
this angle is zero. Write f=gᵖ and

    g=z exp L = z exp h /(1−z)²,    h(z)=Σ hₙ zⁿ.

Then E=Σ n|hₙ|² is finite. Indeed

    n|lₙ−2/n|²/4 = n(|lₙ|−2/n)²/4 + |lₙ|−Re lₙ,

which is bounded by the corresponding summand of D at zero.
In particular ∫ |h'|² over the disk is πE.

## Estimates near the distinguished boundary point

Write τ↓0, t=1−τ. Fix 0<η<1/2. For |z|≤1−ητ set
v=|1−z|/τ. Cauchy–Schwarz gives

    |h(z)−h(t)|² ≤ E log( |1−tz|² / [(1−|z|²)(1−t²)] )
                 ≤ E log((1+v)²/η).

The first logarithm comes from summing Σ |zⁿ−tⁿ|²/n.
When v is bounded, h(z)−h(t)=o(1) uniformly, by applying this
bound to an arbitrarily small energy tail and continuity to the
polynomial head. Also for any fixed α>0 there is a constant C
depending on η,α,E with

    exp |h(z)−h(t)| ≤ C (1+v)^α.

In particular on |z|≤1−ητ and v≥1,

    log |g(z)| ≤ Re h(t) − 2 log τ + o(1).                     (1)

Indeed for v sufficiently large the bound with α=1 absorbs the
factor v^{-2}, and on any remaining compact range use the uniform
o(1). Constants here may depend on fixed η.

## Cutting a disk out of the source

Let Ω consist of ε<|z|<s=1−ητ with |1−z|>τ. Apply the
change-of-variables bound of tail.md to this domain. The upper
radius for g comes from (1). For fixed τ and sufficiently small
ε the minimum modulus on the closure is ε(1+o(1)) as ε decreases
to zero, since g has no other zeros. Thus

    ∫Ω |g'/g|² ≤ 2π [−log ε −2 log τ + Re h(t) + o(1)],      (2)

where ε tends to zero first, then τ. Indeed |g'/g|²=|f'/f|²/p²,
the multiplicity for f is at most p and both logarithmic radii
for f acquire a factor p.

Expand g'/g=1/z + 2/(1−z) + h'. The term |1/z|² integrates
to −2π log ε + o(1). Cross terms with 1/z vanish on the full
concentric annulus by power series, and the removed part costs
o(1) since 1/z is bounded near 1, 1/|1−z| is locally integrable,
and h' is square integrable. The h' square integrates to πE+o(1).
The cross term between 2/(1−z) and h' integrates to

    4π Re h(s²) + o(1) = 4π Re h(t) + o(1).

Indeed on the full annulus the power series give
4π Re(h(s²)−h(ε²)). On the removed part ητ≤|1−z|≤τ,
the squared kernel integral is bounded for fixed η, and the h'
energy tends to zero. The substitution s² for t costs o(1)
by the bounded-v estimate.

Finally over the whole unit disk with |1−z|>τ,

    ∫ 4/|1−z|² = 8 ∫_τ^2 arccos(u/2) du/u
                = −4π log τ + o(1).

The constant vanishes since ∫₀¹ arcsin(x) dx/x=(π/2)log 2.
For example substitute x=sin y and integrate by parts, then
evaluate ∫₀^{π/2} log sin y dy by reflection and the double-angle
identity. The omitted inner disk costs o(1). The omitted outer
strip s≤|z|<1 costs O(η) with an absolute constant. Indeed writing
z=ρ exp(iφ), |φ|≤π, one has |φ|≥τ/2 on the strip outside the cut
since |1−z|≤ητ+|φ|. There |1−z|²≥2φ²/π² for ρ≥1/2.
Integrate φ^{-2} then multiply by the strip thickness ητ.

Comparing these terms with (2), cancel both divergent logarithms.
The result is

    2π Re h(t) + πE ≤ O(η) + o(1).

Take the upper limit as τ decreases to zero, then send η to zero.
We have proved limsup Re h(t)≤−E/2.

## Passing from growth to individual coefficients

Set τ=1/j. On z=t exp(iφ), Cauchy's integral for the coefficient
of zʲ in (1−z)^{-2p} exp(ph(z)) gives

    bₚ₊ⱼ = exp(ph(t)) [ binom(j+2p−1,2p−1) + o(j^{2p−1}) ].

To check the error, factor out exp(ph(t)) and subtract the integral
for the pure binomial. Substitute x=jφ. Then |1−z| is comparable
to (1+|x|)/j for |x|≤πj, and t^{-j} is bounded for j≥2.
After division by j^{2p−1}, the integrand tends pointwise to zero
by the bounded-v estimate. The estimate with α=1/2 gives an
integrable majorant C(1+|x|)^{-3p/2} on the real axis after zero
extension. Dominated convergence proves the formula.

The normalized limsup is therefore at most exp(−pE/2).
If E=0, h vanishes identically and undoing the rotation recovers
the stated equality family. Otherwise the bound is strictly below
one. The argument relies on dyadic.md and the area identities of
tail.md. It has not been formalized in Lean.
