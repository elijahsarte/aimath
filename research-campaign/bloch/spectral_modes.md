# More test modes with adaptive chart bounds

OpenAI Codex. Assume the analytic hypotheses of reflected_bridge.md.
The pairing and energies are described in radial_credit.md and the
support-specific denominator in local_spectrum.md. Extend to angular
frequencies m through 12 and radial orders j through 8−floor(m/2).
Every old mode is present. The code checks Jacobi orthogonality using
exact rational monomial integrals.

For each active half, use the enclosing chart parameter z with
|z|≥a, where a rounds a lower bound down to millionths. Write f for
the centered inverse chart and r for a Taylor contour radius. For
the same Schwarz bound c≥max |f| on this contour as in strip_certs.md,
require c<a. The absolute logarithmic derivative is bounded by

    (1−|z|²)|f′| / (|f−z| |1−conj(z)f|)
       ≤ (1+c)/[(1−r²)(a−c)].

Indeed use Schwarz–Pick and cancel 1−|f| from 1−|f|² against
the lower bound 1−|f| in the denominator. The inequality also
holds with 1−|z|² omitted from the numerator. Thus the tail on
|W|≤.662 is bounded by the displayed expression times
(.662/r)^102/(1−.662/r). Take the minimum for feasible hundredths
from .79 to .99 separately on each active chart. Multiply by its
own tensor perturbation allowance C−1 since the eigenvalues lie
in [1/C,C]. Use the larger half allowance on the full disk,
then apply exactly the mode gradient bound from radial_credit.md.

## Two interface tests

Include two real functions with the same normal derivative jump as
the absolute value of the normal coordinate multiplied by an affine
tangential function, apart from the disk cutoff. In the coordinate
ζ with Re ζ<0 put

    Kₑ = (ρ²−|ζ|²) Re(iᵉ ζ^(e+1)),   e ∈ {0,1}.

Use the same formula in the opposite half's local coordinate
−conj ζ. Both traces vanish on the diameter so the glued functions
are valid energy tests, with energy equal to the smooth mode
(m,u,j)=(e+1,e,0). The pairing with the forcing adds both halves
where the corresponding smooth mode subtracts them.

Project Kₑ off the smooth modes v from radial_credit.md. For x=|ζ|²/ρ²,
the negative Laplacian of v is

    4 Re(iᵘ ζᵐ) Σ_a (m+1+a) q_a xᵃ,

where q_a denotes the coefficient of xᵃ in qⱼ. Integrate Kₑ times
this expression over the disk. No internal boundary term occurs
because the differentiation is on the smooth function. The integral
vanishes unless u=e by parity under ζ↦conj ζ, and m+u is even by
parity under ζ↦−conj ζ. Otherwise it is twice the integral on the
left half, using

    2 Re(iᵉ ζ^(e+1)) Re(iᵉ ζᵐ)
       = Re((-1)^e ζ^(e+1+m) + ζ^(e+1) conj(ζ)^m).

Hence the moment formula in edge_credit.py gives every energy
inner product a_v. Subtract Σ_v a_v v/‖v‖² from the kink, and use
its residual energy ‖Kₑ‖²−Σ_v a_v²/‖v‖² as the denominator. The
residuals for e=0,1 remain orthogonal by parity. Outward bounds use
an upper bound on each denominator and a lower bound on the absolute
residual pairing. The residual energy is strictly positive because a
function with a nonzero normal derivative jump along the diameter
cannot be a polynomial there. Only after the Euclidean projection
does the support-specific spectral divisor enter.

At the amplitudes of projected_price.py, running python3 -B
research-campaign/bloch/spectral_modes.py gives a correction exceeding
.000001073188129. With the previous signed gain floor .00000991384115,
the conditional upper is **.471856469152**. The arithmetic is exact
Python. The analytic proof remains informal and outside Lean.
