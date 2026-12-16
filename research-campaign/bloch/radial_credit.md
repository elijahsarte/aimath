# Resolving the normal-flux jump with radial polynomials

Retain the disjoint disk selection and assumptions of edge_credit.md.
The interface at a diameter contributes a concentrated force. To
recover more energy, allow several different radial polynomials in
each angular mode. Put x=|ζ|²/ρ² and a=iᵉ. Use the real tests

    vⱼ = ρ² fⱼ(x) Re(a ζᵐ),     fⱼ(x) = ∫ₓ¹ qⱼ(t) dt,

where qⱼ is the polynomial

    x^(−m−1) (d/dx)^j [ x^(m+1+j) (x−1)^j ] / j!.

Use m=0,…,8, omit the sine mode at zero, and take
j=0,…,5−floor(m/2). For j=0 this is precisely the previous test.
By the Laplacian in polar coordinates and integration by parts
in x, the normalized Dirichlet pairing for fixed angular mode is

    2c ρ^(2m+4) ∫₀¹ x^(m+1) qⱼ(x) qₖ(x) dx,

where c=1 at angular frequency zero and 1/2 otherwise. Different
angular modes are orthogonal. The script checks directly that the
integral is 1/(m+2+2j) for j=k and zero off diagonal. Thus the
same energy argument applies without any matrix approximation.

In the half-disk calculation the complex gradient becomes

    m ρ² conjugate(a) conjugate(ζ)^(m−1) fⱼ(x)
      − ζ (a ζᵐ + conjugate(a ζᵐ)) qⱼ(x).

The first term vanishes for m=0. Expansion into monomials uses
the same moments with the shifted powers of (1/2+ζ) computed by
a two-term recurrence. For the tail note that by Leibniz

    qⱼ = ∑ₖ binom(j,k) binom(m+1+j,j−k) xᵏ (x−1)^(j−k).

The absolute weights binom(j,k) xᵏ (1−x)^(j−k) sum to one.
Hence both qⱼ and fⱼ have magnitude at most the largest binomial
coefficient binom(m+1+j,r) with 0≤r≤j. Multiply the rigorous
gradient tail allowance in edge_credit.md by precisely this factor.
The symmetry under reflection of each test is unchanged.

## Recovered certificate by OpenAI Codex

Using the unchanged five active families and the local_price.py fee
calculation, scale the amplitudes in millionths to
(3987,3898,1421,0,2046,3520,0). The 70 modes give a correction
above .00000022124130, and a total gain above .00000594318325.
The conditional upper is **.47185884911**. The unscaled gain in
correction energy alone is above .00000020751708, giving .471858853864.
Run python3 -B research-campaign/bloch/radial_credit.py after the
local_price.py prerequisite. The analytic assumptions of
reflected_bridge.md remain in force. Neither the numerical endpoints
nor this use of the test functions has been checked in Lean.
