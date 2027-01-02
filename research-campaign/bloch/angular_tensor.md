# Anisotropic disk energy sees only angular frequency one

OpenAI Codex. Informal lemma for all the interior trials in
disk_credit.md, gap_disks.md and interior_rays.md. Use disk
coordinates z with radius r and normalized area dA/(2π).
Let v be a finite real linear combination of
(r²−|z|²) Re(a_m z^m), with a₀ real. In complex notation
h=v_x+i v_y is the sum over m of

    conj(a_m) conj(z)^(m−1) (m r²−(m+1)|z|²) − a_m z^(m+1).

For m=0 interpret the first term as −a₀ z. In the integral
of h², products of two final terms vanish by rotation. A final
term of order m times an initial term of order n survives the
angular average only if n=m+2. Its radial integral vanishes since

    ∫₀^r t^(2n−1) (n r²−(n+1)t²) dt = 0.

Two initial terms can contribute only for m+n=2. The pair (0,2)
vanishes by the same identity, as does its reverse. Therefore

    ∫ h² = conj(a₁)² r⁶/6.

The Euclidean energy E=∫|h|² has frequency-one contribution
|a₁|² r⁶/3, so |∫h²|≤E/2. Equality holds on that frequency alone.

For the constant symmetric determinant-one tensor T let its larger
eigenvalue be λ≤C. The metric energy is bounded by

    ((λ+1/λ)/2) E + ((λ−1/λ)/2) |∫h²|
      ≤ ((3C+1/C)/4) E.

Here the second coefficient is the modulus of the complex
traceless part, and 3λ+1/λ increases on [1,∞). This estimate
uses the complete disk. It does not price interfaces with
different tensors on opposite sides.

Every lower credit obtained by dividing the Euclidean interior
credit by C can be multiplied by 4/(3+1/C²). Run python3 -B
angular_tensor.py. Exact rational checks cover 961 ordered pairs
of real angular modes through degree 15, including both components
of the nonconjugate product. For the current fixed amplitudes the
minimum factor over the 672 active tiles exceeds 1.0005414.
The earlier edge supports retain their existing prices.
