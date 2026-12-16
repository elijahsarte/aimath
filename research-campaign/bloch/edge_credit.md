# Local Poisson tests crossing tile boundaries

The incircle test of disk_credit.md misses the jump in normal flux.
Consider disks of radius ρ=.433 centered at the flat edge midpoints.
Each half disk lies inside the incident face because its center is
at distance √3/4 from the other two sides. Any two such disks have
disjoint interiors since adjacent midpoints are separated by √3/2.
The test below uses both halves of an edge disk, on which T may have
two different values. Use the same normalized area and analytic
assumptions as disk_credit.md.

## Locating the faces

Enrich the incidence list by retaining the source reflection words.
Rotation by nʲ adds j to all letters modulo three. Verify that all
records at a given rounded key give the same face by finding a common
word using deletions of adjacent equal letters and braids
ababab↔bababa. These moves preserve the source map by the order-six
relations of reflected_bridge.md. Distinct keys still certify distinct
faces. This removes the need for the worst-partition deduction in
the incircle bound.

Select the horizontal edge of each face with a positive horizontal
label and flat centroid modulus at most six. Compute the adjacent
key by appending the horizontal crossing label to the word. For
any match check word equality by the same moves. All its active
strips are accounted for, since the adjacent centroid has modulus
at most seven and the cutoff in strip_weights.md included every
strip occurrence in this range. For an unmatched key T=I. Check
that all other directions are unchanged. Include rotated and mirrored
copies of the selected edges. Under this symmetry shears are rotated
or reflected as matrices because the signs reverse on the mirror
and the normal correction stays unchanged. The source log potential
is invariant, and the test value on an image edge is therefore the
same. Deduplicate by unordered pairs of incident keys.

## Polynomial test functions

Write local central coordinates W=nˡ(1/2+ζ), where l is the label
of the horizontal edge and Re ζ<0 on this half of the disk. On the
other half the adjacent face uses the same l and coordinate −conj ζ.
Use all real tests

    v = (ρ²−|ζ|²) Re(iᵉ ζᵐ),   m=0,…,6, e=0,1,

omitting the zero test. On changing faces this formula picks up
the sign (−1)^(m+e). The tests vanish on the boundary of the disk.
They are orthogonal in Dirichlet energy on the whole disk by angular
orthogonality, with normalized energies ρ⁴ for m=0 and
ρ^(2m+4)/(m+2) otherwise by direct integration. Write b for the
pairing ∫∇v·(T−I)∇R. Testing the correction equation with the sum of
these modes weighted by b divided by the mode energy gives a credit
at least the sum of b² divided by the corresponding energy and by
1.025, via Cauchy–Schwarz as in disk_credit.md. This argument avoids
taking a distributional derivative at the interface.

## Exact half-disk integrals

For the chosen horizontal side the physical coordinates relative
to the edge midpoint have real matrix with columns (0,−(−1)^o)
and (1,0), by the parity formula of strip_certs.md. Thus T−I in ζ
coordinates acts on complex vectors h by t h+d conjugate(h) with

    t=(T₁₁+T₂₂)/2−1,    d=(T₂₂−T₁₁)/2−i(−1)^o T₁₂.

Put a=iᵉ. The gradient of the test in complex notation is

    h = m conjugate(a) ρ² conjugate(ζ)^(m−1)
        − a ζ^(m+1) − (m+1) conjugate(a) ζ conjugate(ζ)^m.

The first term vanishes for m=0. Writing R=Re L in W coordinates as
in disk_credit.md, the pairing integrand is

    Re( nˡ L'(nˡ(1/2+ζ)) (t h+d conjugate(h)) ).

Use the 102 coefficients of L' obtained by series division.
For each term expand (1/2+ζ)^k by the binomial theorem. The normalized
integral of ζ^p conjugate(ζ)^q on this half disk equals
ρ^(p+q+2)/(2(p+q+2)) times the angular mean, which is 1 for p=q,
and −2 sin((p−q)π/2)/(π(p−q)) otherwise. The code stores twice
these moments and divides by two at the end of each test.

For the tail, |W|≤√(1/4+ρ²)<.662. On the circle of radius .79 the
same Schwarz estimate as strip_certs.md bounds |f| by cap<.65,
while |f'|≤1/(1−.79²). Since |z₀|>.65 on the active charts,
|L'|≤1/((1−.79²)(.65−cap)(1−cap)). Cauchy's geometric bound then
controls the omitted powers uniformly. Multiply this bound for the
tail by .025 for the tensor perturbation, by (m+2)ρ^(m+1) for the
test gradient and by ρ²/2 for the total normalized area.

## Selecting disks

The script uses a finite flow problem to propose a subset of the
edge disks and then sums their certified credits directly together
with incircle credits on faces outside all chosen pairs. This is a
disjoint family. No optimality property of the flow code is required.

Run local_price.py followed by
`python3 -B research-campaign/bloch/edge_credit.py`. The exact
Python credit exceeds .00000020138575. Combined with the local
price gain, the conditional upper bound is **.471858856757** under
the informal analytic assumptions of reflected_bridge.md. No new
Lean claim.
