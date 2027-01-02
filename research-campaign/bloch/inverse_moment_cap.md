# Curvature of the balanced sum from its complex moments

OpenAI Codex. This is an informal refinement of moving.py under
the assumptions of lower_angular_complete.md. It resolves the
rectangle [7/20,17/40] × [.95,1] at threshold and target 9/20
using only the previous inverse_arc and inverse_subarc prices.
The same argument works at .4497. These are regional comparisons.

Let θ=2 atan(t), φ=2 atan(tv), with the usual three angles
θ,−θ,π+φ and weights w₁,w₂,w₃ of inverse_disk.md. Subtract from
all three angles a common rotation whose v derivative is

    u=.3−.15(v−.95).

The constant of integration is arbitrary so that any orientation
at an interior point is allowed. Endpoint comparisons are uniform
in the orientation. Call the resulting angles αⱼ and put
gⱼ=∂ᵥαⱼ, thus g₁=g₂=−u and g₃=2t/(1+t²v²)−u. Consider the
weighted projection H=Σwⱼ p(exp(iαⱼ)) at radius R=.59. Its
second derivative in v is

    H″=Re Σ_{k≥2} aₖ R^(k+1) Mₖ/(k+1),
    Mₖ=Σⱼ exp(ikαⱼ) (cⱼ + ik lⱼ − k² fⱼ),
    cⱼ=wⱼ″, lⱼ=2 wⱼ′ gⱼ+wⱼ gⱼ′, fⱼ=wⱼ gⱼ².

Here aₖ are the Taylor coefficients of the derivative. The k=0
term vanishes because the weights sum to one. The linear term is
zero by normalization. The power series can be differentiated
twice termwise on the compact parameter region by geometric decay.
Keeping the three complex phases in the same sum allows cancellation
before bounding the derivative coefficients.

## Exact enclosures

For each of three consecutive t intervals of length 1/40 split
both coordinates in half, producing twelve small rectangles. On
[a,b] × [d,e] enclose c,l,f by rational interval differentiation.
Write bars over their midpoints and Δ for their half widths. For
each k<N=40 evaluate the sum using the midpoint coefficients and
the midpoint angles relative to the first ray. The relative angles
are 0, −4 atan t, π+2 atan(tv)−2 atan t. Their changes from the
center are bounded respectively by

    δ₁=0, δ₂=2(b−a), δ₃=(1−d)(b−a)+b(e−d).

Indeed the third angle has t derivative of magnitude at most
2(1−v) and v derivative at most 2t. Rational unit complex numbers
give all center exponentials exactly. Add to the upper bound for
the modulus of the center sum an error

    Σⱼ [Δcⱼ+k Δlⱼ+k² Δfⱼ+k δⱼ |c̄ⱼ+ik l̄ⱼ−k² f̄ⱼ|].

This follows by first changing the phases at fixed midpoint
coefficients and then changing the coefficients at fixed actual
phases. For k≥N use |Mₖ|≤D k², where

    D=Σⱼ (max|cⱼ|/N² + max|lⱼ|/N + max|fⱼ|).

At each ρ=.80,.82,.84,.86 put x=(R/ρ)². Since |a₂|≤1, Parseval
and Cauchy–Schwarz give the common upper bound

    |H″| ≤ |M₂| R³/3 + R sqrt(((1−ρ²)⁻²−1) S),
    S=Σ_{3≤k<N} |Mₖ|² xᵏ/(k+1)² + D² Σ_{k≥N} k² xᵏ.

The last sum is the exact second geometric moment. The full
Parseval budget is used for k≥3 without deducting any estimate
of the second coefficient's energy.

## Application

Take the maximum of the four local curvature bounds per t interval
after minimizing over ρ on each subrectangle. The maxima are below
.401, .435, .469 respectively. The line v=.95 is already bounded
by the previous horizontal interpolation of the four exchanged
prices. At each target L the lower bound on that line exceeds
L plus the corresponding curvature maximum times .05²/2. The
antipodal hypothesis on v=1 and vertical interpolation now suffice.
At 9/20 the least remaining slack exceeds five millionths. Run
python3 -B inverse_moment_cap.py to verify both thresholds by exact
rational arithmetic. No Lean certification is claimed.
