# Complex sample supports for the projection slope

OpenAI Codex. This improves inverse_slope.md by allowing several
samples off the radial segment and retaining the second coefficient
in the Parseval budget. Under the same normalized derivative
hypotheses the eight-sample bound is |p′(θ)| < .41681 for R=.59.

Rotate the derivative to g(z)=f′(uz) with u=exp(iθ), and write
g(z)=1+Σ_{k≥2} bₖ zᵏ. To upper bound p′(θ)/R subtract

    Re Σⱼ wⱼ (g(zⱼ)−1)

from the real part of Σ_{k≥2} ik Rᵏ bₖ/(k+1). The amount subtracted
is at most Σⱼ (|wⱼ|/(1−|zⱼ|²)−Re wⱼ). The residual coefficient is

    hₖ=ik Rᵏ/(k+1)−Σⱼ wⱼ zⱼᵏ.

Conjugating both samples and multipliers gives the opposite sign
of the derivative and unchanged costs and residual moduli.
Write ρ for the Parseval radius, C=(1−ρ²)⁻²−1 and q=|h₂|.
Let S be an upper bound on Σ_{k≥3}|hₖ|² ρ^(−2k). Since |b₂|≤1,
Cauchy–Schwarz on the tail gives an upper bound for the residual

    max_{0≤t≤1} (q t + sqrt((C−ρ⁴ t²) S)).

Here t=|b₂| and C>ρ⁴. If q²(C−ρ⁴)≥ρ⁸ S, the concave function is
nondecreasing up to one by its endpoint derivative. Otherwise use
the full Parseval bound sqrt(C(S+q²/ρ⁴)). This remains valid if an
upper bound S exceeds the true tail and changes the selected case.

For N=130 calculate h₂ through h₁₂₉ with Gaussian integer products
and rational scaling. The remaining sum is at most

    (1+Σⱼ |wⱼ|)² x^N/(1−x),   x=max(R², maxⱼ |zⱼ|²)/ρ² < 1.

The first entry of each witness is ρ, followed by blocks containing
the real and imaginary parts of zⱼ and then of wⱼ, all in millionths.
The only trusted numerical operations in inverse_slope_disks.py are
integer and rational, including upper square roots by integer square
root with one extra unit at scale 10¹⁴. The analytic argument is
informal. No Lean claim.

## Discovery

inverse_slope_hint.py applies a floating simplex search. It estimates
the squared residual norm by expanding it as a Gram sum of geometric
sequences and a single logarithmic kernel. For separation, choose
Taylor coefficients attaining the relaxed Parseval optimum, truncate
to degree 99 and scan for a violation of the derivative envelope.
Add a small multiplier in the direction of the conjugate predicted
derivative, then search again. None of the floating calculations,
predicted derivatives or convergence assertions enter verification.

Continuing from the eight samples, five additions with
inverse_slope_hint.expand give the thirteen-sample witness. The
exact bound is now below .408187002012, again uniformly without
any antipodal assumption. Run python3 -B inverse_slope_disks.py
to replay both rational calculations.

## A one-sided second derivative estimate

Use hₖ=−k² Rᵏ/(k+1)−Σⱼ wⱼ zⱼᵏ for the second derivative of p,
without a sign reversal. The same cost and square-completion tests
apply. Change the tail majorant to

    (1+Σⱼ |wⱼ|/N)² Σ_{k≥N} k² xᵏ

since k²/(k+1)≤k. Take a real sample with a real multiplier and
five complex samples together with their conjugates. This avoids
spurious imaginary residuals in the real target functional.
inverse_second_hint.py proposes samples numerically. The exact
check in python3 -B inverse_second.py gives p″(θ)<1.768475458794.
This improves the one-sided curvature cap from 1.838257 used by
moving.py. It is an upper bound only. It suffices for moving
interpolation since the second derivatives of p are multiplied
by nonnegative weights times squared angular velocities.

## Recentring the projection range

For a lower bound on p use hₖ=−Rᵏ/(k+1)−Σⱼ wⱼ zⱼᵏ and the same
tail rule as for the slope. The functional being bounded from above
is R−p. The 15-sample witness in inverse_projection.py gives
p>.425607184406. For the upper bound, integrate the derivative
envelope along a radius to get p≤atanh R. Summing the first thirty
terms and bounding the remaining series by a geometric series yields
p<.677666067758. Consequently |p−.55164|<.12604, improving the
previous .135 cap around .55. In the curvature formula for a weighted
sum this change of center has no effect on the derivatives since the
weights sum to one. Run python3 -B inverse_projection.py to verify
the rational calculations, and inverse_projection_hint.py for the
numerical search.
