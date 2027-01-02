# Retaining correction energy by local Poisson tests

Keep the hypotheses and signed amplitudes of local_price.md. In the
regular-value identity of flux.md the nonnegative correction energy
had been dropped. The following test recovers a positive part of it.
All energies and pairings here use the normalization dA/(2π).

Use the incircle of radius ρ=1/2 on the interior of an active tile in
the physical flat coordinates. By conformal invariance of the weak
pairing the correction u of flux.md satisfies, for zero-boundary
tests v supported in this disk,

    ∫ ∇v·T∇u = −∫ ∇v·(T−I)∇R = ∫ v div(T∇R),

where R is the pullback of −log|z| and T=det(A) A⁻¹ A⁻ᵀ is constant
here. The tests extend by zero and are legitimate by approximation.
The matrix norm of A−I is below .012, so T≤1.025 I by the ratio of
extreme singular values.

Write R as the real part of a holomorphic function L in this disk,
and write its second derivative as ∑ hₖ wᵏ, centered at the incenter.
Then div(T∇R) is the real part of the same series multiplied by

    D = T₁₁−T₂₂+2iT₁₂.

Use the finite test

    v = ∑_{k=0}^{15} (ρ²−|w|²) Re(D hₖ wᵏ)/(4(k+1)).

Its negative Laplacian is the first sixteen forcing modes. Orthogonality
on circles makes the pairing exactly ∫ |∇v|², even though the forcing
has further terms. The series is analytic past the circle because
the tangencies are interior points of open edges, away from the pole
and branch points. Integrating the squares gives

    ∫ |∇v|² = Re(D h₀)²/256
        + ∑_{k=1}^{15} |D hₖ|² ρ^(2k+4)/(16(k+1)²(k+2)).

By Cauchy–Schwarz in the T metric the correction energy on that disk
is at least this expression divided by 1.025. Different open tile
disks are disjoint. There is no need to bound the Taylor tail.

In local central coordinates W, differentiate the negative logarithm
of the inverse source chart. Its derivative, up to using a conjugated
chart for an odd tile, is

    −α(1−|z₀|²)/((P−z₀D₀)(D₀−conjugate(z₀)P)),

using P,D₀ from strip_certs.md. Differentiate the series once more.
Absolute values of all coefficients are unchanged when transferring
to the physical frame. For the constant coefficient use conjugation
for an odd face, followed by multiplication by −n^(s+j), since the
physical frame map is −i(−1)^o n^(s+j) times W or its conjugate,
with rotation j. The code uses real enclosures from the existing
complex ball arithmetic.

Use the same incidence keys as local_price.md. To avoid inferring
tile equality from approximate coordinates, minimize the sum of
credits over every partition of a key into actual tiles. Each block
uses the tensor of its signed labels and a chart from its first
record. All genuine overlaps were included by strip_weights.md. Omitted
tiles retain nonnegative energy.

Run local_price.py and then
`python3 -B research-campaign/bloch/disk_credit.py`. The exact Python
credit exceeds .00000016447355. Added to the prior gain, this gives
conditional upper **.471858874174** under the informal assumptions
of reflected_bridge.md. The analytic argument is outside Lean.
