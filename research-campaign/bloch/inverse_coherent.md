# Coherent derivative samples and the conditional .451 comparison

OpenAI Codex. Use the assumptions in inverse_quarter.md and the
same phases, moving orientation, and moments as inverse_moment_cap.md.
The desired vertical cap is one-sided, which permits a linear
combination of samples with a signed constant term.

At any fixed interior point rotate the derivative so the phase of
the first ray is zero. This preserves the coefficient normalization
and disk envelope. Write F(z)=1+Σ_{k≥2} aₖ zᵏ for this derivative,
and write bₖ=Rᵏ Mₖ/(k+1), R=.59. The required quantity is

    H″/R = Re Σ_{k≥2} aₖ bₖ.

For complex numbers λⱼ and samples |zⱼ|≤.81 subtract and add
Σⱼ λⱼ(F(zⱼ)−1). The upper bound from the sample part is

    C=Σⱼ (|λⱼ|/(1−|zⱼ|²)−Re λⱼ).

Parseval for F at ρ=.90 and Cauchy–Schwarz on the remainder give

    H″ ≤ R(C + sqrt(((1−ρ²)⁻²−1) S)),
    S=Σ_{k≥2} |bₖ−Σⱼ λⱼ zⱼᵏ|² ρ^(−2k).

For 2≤k<N=90 subtract the sample sum from the midpoint approximation
before taking absolute values, then add the interval and phase
errors of inverse_moment_cap.md times Rᵏ/(k+1). For k≥N put
T=Σⱼ |λⱼ| and take D with |Mₖ|≤Dk² from the same note. A bound
for the tail of S is

    (D+T/N)² Σ_{k≥N} k² (.81/ρ)^(2k).

All coordinates of samples and multipliers are integers divided by
10⁷. The numerical exchange in inverse_coherent_hint.py proposes one
set per t subinterval, applied uniformly in v. Only the saved data
and rational enclosures in inverse_coherent.py enter the check.

## Assembly

Reprice inverse_renew at .451 and offset .018. Keep the reflected
band and angular partition of inverse_core_finish.md. The 30 weak
core cells lie in seven rectangles listed in inverse_core_boxes.py.
At each corner take the best available unconditional or hybrid
price used there. The minimum of their interpolated lower bounds
exceeds .451496. The upper strips require finer work.

Use the 11 supplementary prices of inverse_strip_refine with the
previous angular run data. On [.9,.95] and the small left rectangle
every lower interpolation passes. The last three continuations
from .95 to 1 fail the earlier test. Reprice four new witnesses
at v=39/40 in inverse_top_strip and interpolate over [.95,39/40].
All three middle rectangles and the first continuation from 39/40
pass. The two remaining old continuation floors fall below .451.
For these use the coherent sample bound above on a 3 by 3 and an
8 by 8 subdivision of the last two rectangles, respectively.
The curvature maxima are below .336787 and .330117. If H₀ is the
horizontal lower bound at v=39/40 and K the local maximum across
subdivisions, then H₀−K(1/40)²/2 exceeds .451007 and .451001
respectively. The antipodal hypothesis at v=1 finishes the
interpolation as in inverse_angular_run.md.

Run python3 -B inverse_core_boxes.py for the joint test. The
negative controls for the two older interpolation methods are in
inverse_strip_refine.py. The new inequality and the endpoint are
conditional on the analytic inputs, with exact Python checks and
no Lean certification.
