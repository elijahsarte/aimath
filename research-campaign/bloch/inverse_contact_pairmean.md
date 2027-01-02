# Pair derivative and one angle shared by both samples

OpenAI Codex. Retain the analytic assumptions and notation of
inverse_contact_mix.md. Let J=(q′(π/2)+q′(−π/2))/2. It is
unchanged by centering. We now use

    Y(t)=5 M(t,0)+7 M(t,.232),
    A+E+ξ(C+D)+Y(t)−λ(E−S)−μ(H−.447)−η(I−.00055)−χJ < P.

The rows of inverse_contact_pairmean.py use the following data.

| t | d | P |
|---:|---:|---:|
| .088941 | 89 | 24.0577 |
| .094929 | 95 | 24.0534 |
| .100914 | 101 | 24.0342 |

Include the new coefficient −χ i k cₖ/(k+1) in the old
support calculation, where cₖ=cos(kπ/2). The constant term is
unchanged apart from the new mean weights. Keep the previous
2k² majorant at k≥360 using λ<300, μ<16, |η|<4 and |χ|<3.
All 38 support points per row and the four coefficients were
proposed numerically. The verification uses integers and
rational arithmetic with the previous explicit tail bounds.

## Interpolating the derivative term

Since J+D≥−Kg and J−D≤Kg by integration from the respective
minima, we have |J|≤KG+D. Use the earlier upper bound
D≤VG²/6−2(S−L)/G for this and for the positive coefficient
μ cos θ−η sin θ−ξ. Here μ>0, so in H use

    q(θ) ≤ L+K(|t−α|+10⁻⁶)²/2.

In interpolating the rows keep η q′(θ) separate. On an interval
of width h with interpolation weights a,b, the weighted average
of η q′(t) differs from the product of the two averages by

    ab (η₁−η₂)(q′(t₁)−q′(t₂)).

Its absolute value is at most 3.714 |η₁−η₂| h/4. The interpolated
derivative differs from q′(α)=0 by at most Vh²/8. Multiplying
by the bound 4 for |η| and also charging 4·3.714·10⁻⁶ for
replacing θ by t proves the stated correction in the code.
Use the preceding interpolation error for the two means. The
angle β of the second sample uses the alternating series for
arctangent through degrees seven and nine.

## Secant lower bound and tangent comparison

Use r,z,l,w,O,v as in the last section of inverse_contact_mix.md,
and put Z≥|z|. Write Δ=q(b)−m at the unrotated middle sample.
The same rotated argument, leaving the unrotated value intact,
gives

    2Δ ≥ a − p z²,
    a = 2 max(0,v−L−O)/(w(1−l)²),   p=V l Z/3.

Indeed the upper bound for the rotated increase is
(1−l)²[Δ+Vl|z|³/6]. If v−L−O≤0 use Δ≥0.

The upper bound K on q″ gives a lower bound on q along the
unrotated chord by subtracting K z² u(1−u)/2 from the linear
interpolant at fraction u from b towards α. Integrate with
weight 2u. The contribution of q to M(α,b) is at least
m+Δ/3−K z²/12 and also at least F. The q″ contribution is
exactly 2Δ/z². Thus

    M(α,b) ≥ F + a/z² − p + max(0,a/6−Z²(p/6+K/12)).

Both displacements are nonzero on the boxes under consideration.
For b=0 use z²=α² and for b=β bound z² by (β₊−α)² using
the upper endpoint β₊. The weighted sum of the lower bounds
is convex in the unknown α with all box constants fixed.
Take its tangent at the midpoint of the angle interval. On
each segment of the upper price interpolation, both comparisons
are affine, so test the endpoints of the intersection with the
angle interval. This keeps the same α for both samples.

## Evidence

Run python3 -B inverse_contact_pairmean.py for reconstruction.
On the prior validated input the exact Python eastern component
rechecked three support rows, the transferred and joint prices
and the partition at .4527495. It used 39 ordinary, ten midpoint,
24 earlier integrated, zero separately rotated, eight second-arc
and 77 new leaves. The .45274955 trial leaves a box near
(.38805,.99005). The conditional global comparison retains the
earlier western, interior, shifted and Hermite checks.
No Lean promotion.
