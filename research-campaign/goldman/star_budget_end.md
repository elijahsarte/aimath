# Terminal estimates for the explicit defect exponent

OpenAI Codex. Proposed conditional result. For sufficiently large
p the Goodman comparison in every row holds for vanishing order
at least p−p^.001, assuming the uniform analytic estimates used
in star_budget.md, star_vanish.md and star_fixed_radius.md.
This gives a specified exponent for the earlier conditional
power range. It does not provide an effective threshold.
Use the localization and notation of star_budget, and W=η+Δ.
In particular W is bounded and Y+‖Im q‖≤C H⁴√W.

## Small rows

Here η≤C H p^(−.8) by the slope estimate, the slope change and
the energy inequality, since also Y≤C H. The preliminary
alignment gives Δ≤C H p^(−.7) after renormalization, |Z|≥c/H
and cos φ=1−o(1) by the last argument of star_power_small.
Use its exact comparison along the straight segment at fixed q.

In the J=m+d norm, the nonlinear derivative of the exponent
has real size ≤C J² W/p and imaginary size ≤C J²√W/p by
θ²≤C H¹⁰ W/p². Along the segment both exponential families
have factorial bounds 2 and imaginary bounds C J²√W/p.
Consequently the nonlinear part of the differentiated signed
sum has real size ≤C H⁴ J² W/p and total size ≤C H J²√W/p.
Indeed pair the imaginary direction with Im q or with the
imaginary derivative kernel. The latter gains J²√W/p
relative to the 4l J^l majorant by its two-factor formula.
All powers above two sum geometrically as in star_power.

The linear term is −e C_m a_{m−1}(x) u₀(x). Its first factor
after −e is m(1+O(H p^(−.7))) and
|u₀(x)−t₀|≤C H(dη+d²√W/p) by inverse convolution at radius d.
Thus the error after extracting −me t₀ costs C H³ p^(−.6) W.

For positive modes differentiate the formula for P(x) in
star_power_small. Each factorial-normalized derivative of a or
the inverse exponential costs C J√W, with real part ≤C J W
because the imaginary direction gains J²√W/p on pairing.
Consequently |uₖ'|≤C H J d^k√W and its real part costs
C H⁴ J d^k W using Im q. Similarly |Im uₖ|≤C H⁴ d^k√W.
Summing the geometric series with ratio md/n² bounds the
derivative of P by C H⁴ J(md/n²)√W, its real part by the
same with W. Conjugating the final tₖ costs C Y md/n² with
a further J²√W/p for the real part.

Collecting, M−Z=−me t₀+E₁ where

    |Re E₁| ≤ C H⁴ p^(−.6) W,
    |Im E₁| ≤ C H⁴ p^(−.6) √W.

The imaginary projection gains |sin φ|≤C H³√W. The modulus
remainder is bounded above by C H |M−Z|², using the tangent
inequality for the square root. Since m²η≤C H p^(−.6), all
errors are ≤C H⁹ p^(−.6) W. The possible loss mθ² is o(W)
too. The main loss Δ+c mη contradicts strict failure even if
W=0, with every error then zero.

## Large rows

Write h=mη for v→0 and h=pη for v bounded below. On each
subsequence the first exponential comparison in star_fixed_radius
or the two Gaussian bounds in star_vanish give h=O(log p)
using R≥c/H. For v→0 the first crude bound gives η=o(1)
before completing the square, and mθ²≤C H⁴/p. For positive
radius pθ² satisfies the same estimate. No factor depending
on H multiplies h in the negative exponent.

In the d norm the real and imaginary exponent changes cost
C(Hη+H²θ²/p) and C H²√η/p. Both tend to zero. Applying
star_transport as in star_absorb gives

    |Re(Z*−Z)| ≤ C H¹³(η+Δ/p).

Indeed multiply the real change plus the squared imaginary
change by C H, and the imaginary change by C H⁴√W. Use
√(ηW)≤η+Δ and the displayed bound on θ² in star_budget.
For fixed positive radius this and the error pθ² contradict
Δ+c pη R as in star_fixed_radius since H¹⁴/p→0.

For v→0, Re M*=1+O(H²/(nv))=1+o(1) by the ratio test, hence
R≥1−o(1) by transport and h=O(1) by repeating the Gaussian
estimate. The reference imaginary part and the norm of the
odd multiplier are ≤C H Y/(nv). Consequently the extra cost
in passing from Re M* to |M*| is at most C H¹⁰ W/(nv)².
In star_vanish the remaining costs beyond o(h) are bounded by

    C (pθ² + H√h Y/n) ≤ C H¹⁰ (h+Δ)/p.

Here the Gaussian constants are absolute because H²/(nv)→0.
Together with H¹³/m→0 this gives a contradiction to the main
loss Δ+c h, again with zero errors if both deficits vanish.
The dichotomy follows by subsequence extraction. All
analytic prerequisites and the asymptotic reasoning remain
informal. The exponent bookkeeping check is separate.
