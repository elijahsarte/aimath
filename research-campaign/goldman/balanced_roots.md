# All Goodman rows from cancellation among roots

**Informal theorem.** Keep the shifted normalization and logarithmic
derivative hypotheses of cluster.md, but replace its radius hypothesis
by the following test on the elementary symmetric functions eₖ of
the p preimages aᵢ of w. Put η=10⁻⁶(3/5)ᵖ. Assume

    Σ_{k=1}^p k 2ᵏ |eₖ| ≤ η/(1+η).

Then every Goodman inequality holds strictly, with the same .999
margin relative to |c| as in cluster.md. In particular for p≥110
the preimages may be the vertices of a regular p-gon centered
at zero with radius up to 1/4. The test admits perturbations of
such a polygon. It is an alternative sufficient condition.

## Cancellation in the flux

Write T(z)=∏(1−aᵢz) and Sₙ=Σ aᵢⁿ. Then T has no zero
on |z|≤2 by the coefficient bound, so |aᵢ|<.5. In the power
series norm Σ 2ⁿ |uₙ|, expand 1/T by the geometric series.
Both 1−T and zT' have norm at most η/(1+η), hence

    Σ 2ⁿ |Sₙ| ≤ η

by −zT'/T=Σ Sₙzⁿ. For every R≥.5 the series for the
logarithms in B give |log(B/zᵖ)|≤2η, with the branch specified
in cluster.md. Also for b=log|B|, |R ∂ν b−p|≤2η since radial
differentiation just cancels the denominators n in those series.

Set s=η/p, K=1+4s. In the weighted area argument for radii
ρ→1 the sum of the p Poisson kernels is ≤p+2Σ |Sₙ|ρ^{-n}
≤p+2η for ρ>.5. Thus (1) in cluster.md still holds. Its
consequence at R=.5 gives |Re L|≤K·.34/.66<1. Taking Fourier
coefficients there shows |lₙ|≤2·2ⁿ, so

    |Σᵢ Re L(R² aᵢ)| ≤ 2η.

In the calculation of (2) in cluster.md the maximum log modulus
error is now at most 2s, the normalized b flux error is at
most 2s(1+2s)≤3s, and the last sum costs at most 2s.
This is within the prior 14s allowance. The tail proof therefore
holds unchanged since ps≤10⁻⁶ and the radii used are ≥.5.

## Extracting short coefficients at two different radii

The normalized g=B exp(pL) need not resemble zᵖ exp(pL)
pointwise on very small circles. Compare their coefficients
at radius .5 instead. On this circle |exp(pL)|≤(8/5)ᵖ since
.66^{-K}<8/5. Indeed .66^{-4s}≤exp(4s·.34/.66)
≤1+4s/.66 for the stated range of s. Consequently

    |[z^{p+j}](g−zᵖ exp(pL))|
      ≤ 2ʲ (8/5)ᵖ [exp(2η)−1] < .001 · 2ʲ.

For 0≤j≤p this costs at most .001 times the Goodman binomial
by the factorial estimate in short_fix.md. At j=0 it gives
|dₚ|>.999. At j=1 use |p l₁|≤.1p. At 2≤j≤p apply the
short_fix.md comparison directly to zᵖ exp(pL) at j/(2p).
That comparison uses only (1) with the extra factor
E^{4sp}≤exp(40η), so the .99 margin still suffices after
adding the .001 error.

For j>p in the middle range all comparison radii in cluster.md
are at least .5. Use g directly with extra factor exp(42η)
instead of exp(43·10⁻⁶). This proves the theorem.

For a regular polygon of radius r only |eₚ|=rᵖ is nonzero.
The test at r=.25 is p(5/6)ᵖ(1+η)≤10⁻⁶. It holds strictly at
110 and the left side decreases thereafter. Run python3 -B
research-campaign/goldman/balanced_roots.py for the rational
comparisons and finite test function. This uses the prior
radial estimates of cluster.py and is not a Lean proof.
