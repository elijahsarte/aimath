# Resolving the tangential profile of an interface flux

OpenAI Codex. This extends spectral_modes.md under the same conditional
analytic assumptions. Keep the 153 smooth test functions. For each
e=0,1 replace the simple kink by eight functions on the half disk,

    Kₑᵢ = ρ² fᵢ(|ζ|²/ρ²) Re(iᵉ ζ^(e+1)),     0≤i≤7,

using the complex imaginary unit in the real part and the antiderivative
fᵢ of radial_credit.md at m=e+1. As before glue each with its
reflection. Before projection these kinks are orthogonal since the
integrand on either half is the corresponding smooth-mode integrand
and the product is reflection invariant. Their energies equal those
of the corresponding smooth modes. Cosine and sine residuals remain
orthogonal by tangential parity.

Project all kinks off the smooth basis by the same half-disk moment
calculation, replacing the linear cutoff with the polynomial ρ²fᵢ.
Let Pᵢᵥ be the original energy inner product with the smooth mode v
and let dᵥ denote its energy. With δᵢ the energy of Kₑᵢ the residual
Gram matrix and residual forcing vector are

    Gᵢⱼ = δᵢ [i=j] − Σᵥ Pᵢᵥ Pⱼᵥ/dᵥ,
    bᵢ = b(Kₑᵢ) − Σᵥ Pᵢᵥ b(v)/dᵥ.

Certify positive pivots in ordinary symmetric elimination. Each step
subtracts Gⱼᵢ/Gᵢᵢ times row i from later row j and applies the same
operation to the right side. Completing the energy square at each
step leaves the contribution bᵢ²/Gᵢᵢ at the current pivot, with the
updated vector and trailing matrix used at later steps. All elimination
multipliers are enclosed in fixed-point balls and pivot denominators
rounded upward. The exact certificate uses no eigenvalue approximation.

A first run with the short π interval from edge_credit.py could
not resolve the sixth pivot. In the projection matrix alone the
script now uses 50 terms of the alternating arctangent series with
its next-term enclosure in Machin's formula

    π = 16 arctan(1/5) − 4 arctan(1/239).

This identity follows from the double-angle formula twice giving
tan(4 arctan(1/5))=120/119 and then the subtraction formula giving
one. The difference lies between zero and π/2. In each required
moment the index difference is odd by parity, so the nonzero sine
factor is exactly ±1. The original forcing enclosures, with their
wider π allowance, remain valid.

The exact run python3 -B research-campaign/bloch/kink_basis.py
certifies all 16 positive residual pivots and more than .000001083798662
of correction energy. With the same gain floor from projected_price.py
the conditional upper becomes **.471856464146**. No Lean claim.
