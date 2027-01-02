# A single derivative sample controls the angular slope

OpenAI Codex. Under the normalized derivative hypothesis of
lower_angular_complete.md let p(θ)=Re(f(R exp(iθ)) exp(−iθ)),
R=.59. Then uniformly in θ

    |p′(θ)| < .5992.

This improves the .84 first-derivative cap used in moving.py.
Write f′=1+Σ_{k≥2} aₖ zᵏ and fix u=exp(iθ). For either sign ε=±1,

    ε p′(θ)/R = Re Σ_{k≥2} i ε k/(k+1) Rᵏ aₖ uᵏ.

Subtract the real part of (m+i ε l)(f′(ru)−1), for r=.66, m=.03,
l=.44. The subtracted part is at most hypot(m,l)/(1−r²)−m by
the derivative envelope. The remaining coefficient of aₖuᵏ has
squared modulus

    sₖ=(k Rᵏ/(k+1)−l rᵏ)² + m² r^(2k).

The choice r slightly outside R brings the sample phase into close
agreement with the low-degree terms. Bound the k=2 contribution by
√s₂ using |a₂|≤1. Cauchy–Schwarz and Parseval at ρ=.84 give the
following upper bound on the contribution for k≥3,

    sqrt((((1−ρ²)⁻²−1) Σ_{k≥3} sₖ ρ^(−2k))).

Both estimates may be used at once since the full nonconstant
energy budget bounds its tail. At k≥80 dominate the sum by
((1+l)²+m²) x⁸⁰/(1−x) for x=(r/ρ)². The script inverse_slope.py
checks that the sum of these three bounds times R is less than
.5992 with exact rationals and upward rounded square roots. The
argument is independent of the antipodal threshold and uses no
balanced-triple assumptions. Analytic proof informal, no Lean result.
