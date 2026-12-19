# Positive saddle radii with subpower defect

OpenAI Codex. Informal conditional argument. Assume the analytic
inputs through (5) of star_power.md along the large-row failure
sequence, including the angular flux, propagation and annular
comparison of star_clusters.md and star_annulus.md as extended
in star_one.md. Fix any lower bound v≥v₀>0. Constants may depend
on v₀. Write K for varying quantities bounded by p^o(1).

Use a fixed inner radius a sufficiently small in terms of v₀.
Write D for the coefficientwise real part of B, and g for the
exponential of the constant Laurent coefficient of log D.
On the doubled fixed annulus the mode estimates of star_power
give B−1 of size K/p, with imaginary coefficients of size
θ=K Y/p, also in any fixed derivative norm. More precisely the
bounds are in the absolute Laurent norm at both endpoints, so
logarithm series converge there. The linear term in log(B/D)
has imaginary antisymmetric coefficients and vanishing constant.
As log B has zero constant, g=1+O(θ²). In particular these
estimates use no constant exponential in the defect.

Use P₀=P+log(D/g)/p+Cₐ θ² z as in star_one. Its correction
multiplied by p tends uniformly to zero since Y≤K. The bottom
arc proof uses the absolute energy constants in (2) of star_one,
and the even and odd log discrepancies O(θ²), O(θ) above.
Consequently the assumed comparison with height loss cη yields

    |M| ≤ exp(−c pη) (Re M* + K Y²/p).

Indeed dropping exp(p Cₐ θ² z)/g from the normalized reference
costs O(p θ²) by integrating the absolute pure saddle weight,
whose integral divided by its signed integral stays bounded
uniformly up to v tending to one. The remaining multiplier D
takes precisely the real part of the signed reference coefficient.
The same estimate with D−1 shows Re M*=1+O(K/p).

There is a short absorption argument even if R initially has
only the weak lower bound 1/K. Failure and exp(x)≥1+x first
give 1+c pη < 2K. This licenses the small-norm transport step
of star_absorb.md with h=pη, giving

    Re M* = Re Z* ≤ R−Δ + K(η+Δ/p).

Keep the exponential on the failure side. Since
Y²≤K(Δ+η/p²), the resulting strict inequality reads

    Δ + c pη R < K(η+Δ/p).

This is impossible as p dominates K², including when both
deficits vanish. Thus the positive-radius argument needs neither
a limiting phase nor a separate proof that pη tends to zero.
This is conditional on the earlier analytic comparisons. The
scalar absorption alone is formalized in FixedRadius.lean.
